#!/usr/bin/env bash
# Runs every check required by the plan's Definition of Done (§16) for P0/P1.
# The stages, what each builds and relies on: docs/check-stages.md (#249).
# Update it when adding or reordering a stage.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
# #211: every run starts with its own empty translation-validation cache
# (never the user's cache, never a previous run's entries)
DOMAINC_CACHE_DIR="$(mktemp -d)/tv"
export DOMAINC_CACHE_DIR

echo "== go vet / go test (unit, fake worker)"
test -z "$(gofmt -l cmd internal tests)" || { echo "gofmt needed:"; gofmt -l cmd internal tests; exit 1; }
go vet ./...
go vet -tags e2e ./tests/e2e
go test ./...

echo "== package, before any other Lean build (#239)"
# The package is built first, so in a clean run (CI, compiler/.lake/build
# removed) it holds only what scripts/package.sh builds itself: the install
# and user smokes below then use a package made from nothing else.
# one version everywhere (the package name, the release tag, the worker's
# report): a copy with any one of them changed is refused
scripts/version-check.sh
vc_tmp="$(mktemp -d)"
for f in internal/cli/cli.go compiler/lakefile.toml compiler/DomainC/Protocol/V1.lean README.md; do
  rm -rf "$vc_tmp/r"; mkdir -p "$vc_tmp/r"
  for g in internal/cli/cli.go compiler/lakefile.toml compiler/DomainC/Protocol/V1.lean README.md; do mkdir -p "$vc_tmp/r/$(dirname "$g")"; cp "$g" "$vc_tmp/r/$g"; done
  if [ "$f" = internal/cli/cli.go ]; then
    sed 's/^const Version = "\(.*\)"$/const Version = "\1.9"/' "$f" > "$vc_tmp/r/$f"
  else
    sed 's/\([0-9]\)\.\([0-9][0-9]*\)\.\([0-9][0-9]*\)/\1.\2.\39/g' "$f" > "$vc_tmp/r/$f"
  fi
  cmp -s "$f" "$vc_tmp/r/$f" && { echo "version-check test: the change to $f did nothing"; exit 1; }
  if scripts/version-check.sh "$vc_tmp/r" >/dev/null 2>&1; then echo "version-check accepted another version in $f"; exit 1; fi
done
rm -rf "$vc_tmp"
echo "version-check rejects another version in each of the 4 files"
archive="$(scripts/package.sh | tail -1)"
# package-check refuses an incomplete library: try it on a copy of the
# package without one .olean
pc_tmp="$(mktemp -d)"
tar -xzf "$archive" -C "$pc_tmp"
pc_inst="$(echo "$pc_tmp"/domainc-*)"
scripts/package-check.sh "$pc_inst" | tail -1
rm "$pc_inst/compiler/.lake/build/lib/lean/DomainC/Model/DecideOk.olean"
if scripts/package-check.sh "$pc_inst" >/dev/null 2>&1; then echo "package-check accepted a package without DecideOk.olean"; exit 1; fi
echo "package-check rejects a package without DecideOk.olean"
rm -rf "$pc_tmp"

echo "== lean build (worker, audit self-test, compile-time tests)"
scripts/gmp-build.sh
(cd compiler && lake build domainc-worker domainc-worker-test audit-selftest irts-selftest tv-selftest Tests.Backend Tests.IR Tests.Lower Tests.AccountSpec Tests.Explore Tests.Derive Tests.Fixtures.ProofRecipe)

echo "== module boundaries (IR must not depend on frontend/backend/CLI protocol)"
if grep -hE '^import ' compiler/DomainC/IR/*.lean | grep -vE '^import (DomainC\.IR\.|Lean\.Data\.Json$)'; then
  echo "IR imports a forbidden module"; exit 1
fi

echo "== proof audit self-test"
compiler/.lake/build/bin/audit-selftest

echo "== translation validation self-test (genuine lowering accepted, wrong lowering rejected)"
# one process per check (#130): memory is not reclaimed between environments
tv_checks="$(compiler/.lake/build/bin/tv-selftest --list)"
test -n "$tv_checks" || { echo "tv-selftest --list returned nothing"; exit 1; }
for c in $tv_checks; do
  compiler/.lake/build/bin/tv-selftest "$c" || { echo "translation validation self-test '$c' failed"; exit 1; }
done

echo "== no sorry/admit/native_decide in trusted sources"
if grep -rnE '\b(sorry|admit|native_decide)\b' --include='*.lean' compiler/DomainC compiler/Main.lean compiler/Registry.lean examples \
    | grep -vE '^\S+:[0-9]+:\s*(--|/-|\*)' | grep -v '`sorry`\|`admit`\|`native_decide`\|sorryAx\|(sorry/admit)\|(from `sorry`'; then
  echo "found forbidden tactic in trusted sources"; exit 1
fi

echo "== domainc check (audit of registered entries)"
go build -o bin/domainc ./cmd/domainc
DOMAINC_COMPILER_DIR="$root/compiler" bin/domainc check --entry Domain.Order
# ADR-0067 stage 1: the saga obligations of the fulfillment example
DOMAINC_COMPILER_DIR="$root/compiler" bin/domainc check --entry Domain.Fulfillment
# ADR-0067 stage 4: a saga with two commands in flight at once
DOMAINC_COMPILER_DIR="$root/compiler" bin/domainc check --entry Domain.Checkout

echo "== negative Lean tests (must fail for the intended reason)"
tests/negative/run.sh

echo "== e2e (tsc strict, mypy strict, differential, golden, regeneration)"
(cd tests/ts && npm ci --no-audit --no-fund >/dev/null)
# mypy --strict on the generated Python layers and modules
# (TestPythonLayersStrictTypes, TestPythonModulesStrictTypes):
# the mypy in DOMAINC_MYPY, else the one on PATH. Without one the check is
# skipped, and this says so; in CI (CI=true) it is required. CI installs the
# versions in tests/mypy-requirements.txt and sets DOMAINC_MYPY.
if [ -z "${DOMAINC_MYPY-}" ]; then DOMAINC_MYPY="$(command -v mypy || true)"; fi
if [ -n "$DOMAINC_MYPY" ]; then
  mypy_version="$("$DOMAINC_MYPY" --version)" || { echo "DOMAINC_MYPY=$DOMAINC_MYPY does not run"; exit 1; }
  echo "mypy: $mypy_version ($DOMAINC_MYPY)"
elif [ "${CI-}" = true ]; then
  echo "mypy not found: CI must set DOMAINC_MYPY (see tests/mypy-requirements.txt)"; exit 1
else
  echo "mypy: not found, so mypy --strict on the generated Python layers and modules is SKIPPED (set DOMAINC_MYPY or put mypy on PATH)"
fi
export DOMAINC_MYPY
scripts/e2e-sharded.sh

echo "== README quickstart (clean demo dir, GMP's mirrors unreachable)"
# #321: the quickstart runs with curl failing for GMP's mirrors, so it must
# pass on the GMP this machine has (scripts/gmp-offline-test.sh)
scripts/gmp-offline-test.sh --smoke | tail -3

echo "== CI job classification (runner not acquired vs test failure)"
scripts/ci-outcome-test.sh | tail -1

echo "== licenses"
# #263: the SBOM checked is the one in the package (extracted from the
# archive), against the worker in the same package
lc_tmp="$(mktemp -d)"
tar -xzf "$archive" -C "$lc_tmp"
lc_inst="$(echo "$lc_tmp"/domainc-*)"
scripts/license-check.sh "$lc_inst"
# ... and it refuses an SBOM that leaves out a statically linked library
cp "$lc_inst/sbom.cdx.json" "$lc_tmp/sbom.orig.json"
node -e 'const s=require(process.argv[1]); s.components=s.components.filter(c=>!c.name.startsWith("GNU MP")); process.stdout.write(JSON.stringify(s))' "$lc_tmp/sbom.orig.json" > "$lc_inst/sbom.cdx.json"
if scripts/license-check.sh "$lc_inst" >/dev/null 2>&1; then echo "license-check accepted an SBOM without GMP"; exit 1; fi
echo "license-check rejects an SBOM without GMP"
# #278: ... and one that gives domainc another license than Apache-2.0
node -e 'const s=require(process.argv[1]); s.metadata.component.licenses=[{license:{id:"MIT"}}]; process.stdout.write(JSON.stringify(s))' "$lc_tmp/sbom.orig.json" > "$lc_inst/sbom.cdx.json"
if scripts/license-check.sh "$lc_inst" >/dev/null 2>&1; then echo "license-check accepted an SBOM that gives domainc the MIT license"; exit 1; fi
echo "license-check rejects an SBOM that gives domainc another license"
cp "$lc_tmp/sbom.orig.json" "$lc_inst/sbom.cdx.json"
printf 'changed\n' >> "$lc_inst/LICENSE"
if scripts/license-check.sh "$lc_inst" >/dev/null 2>&1; then echo "license-check accepted a package whose LICENSE differs"; exit 1; fi
echo "license-check rejects a package whose LICENSE differs"
cp "$root/LICENSE" "$lc_inst/LICENSE"
# #293 (ADR-0061): each way a package can fail GMP's LGPL conditions is
# refused, by the check meant for it (the message is matched, so a package
# refused for another reason does not pass for this one)
gmp_lib="$(if [ "$(uname -s)" = Darwin ]; then echo libgmp.10.dylib; else echo libgmp.so.10; fi)"
gmp_sbom() { node -e 'const fs=require("fs"),f=process.argv[1],s=JSON.parse(fs.readFileSync(f));const c=s.components.find(c=>c.name.startsWith("GNU MP"));eval(process.argv[2]);fs.writeFileSync(f,JSON.stringify(s))' "$1/sbom.cdx.json" "$2"; }
gmp_reject() { # <what> <expected message> <command run in a copy of the package, as $1>
  local what="$1" msg="$2" n="$lc_tmp/neg"
  rm -rf "$n"; cp -R "$lc_inst" "$n"
  eval "$3"
  if scripts/license-check.sh "$n" > "$lc_tmp/out" 2>&1; then echo "license-check accepted a package with $what"; exit 1; fi
  grep -qF -- "$msg" "$lc_tmp/out" || { cat "$lc_tmp/out"; echo "license-check refused a package with $what, but not with: $msg"; exit 1; }
  echo "license-check rejects a package with $what"
}
gmp_reject "GMP statically linked into the worker (audit-selftest links it so)" "the worker defines GMP's symbols" \
  'cp compiler/.lake/build/bin/audit-selftest "$n/compiler/.lake/build/bin/domainc-worker"'
gmp_reject "no bundled libgmp" "the bundled GMP library" 'rm "$n/compiler/.lake/gmp/lib/$gmp_lib"'
gmp_reject "another libgmp loaded than the bundled one" "not the bundled" \
  'mkdir "$n/other"; cp "$n/compiler/.lake/gmp/lib/$gmp_lib" "$n/other/"; export GMP_CHECK_LIBRARY_PATH="$n/other"'
unset GMP_CHECK_LIBRARY_PATH
gmp_reject "a changed libgmp (SBOM hash)" "SHA-256" 'printf x >> "$n/compiler/.lake/gmp/lib/$gmp_lib"'
gmp_reject "no LGPL text" "COPYING.LESSERv3 is missing" 'rm "$n/third_party/gmp/COPYING.LESSERv3"'
gmp_reject "another text in place of the LGPL" "is not the LGPL v3" 'cp "$n/third_party/gmp/COPYINGv2" "$n/third_party/gmp/COPYING.LESSERv3"'
gmp_reject "no GMP notice" "NOTICE.md is missing" 'rm "$n/third_party/gmp/NOTICE.md"'
gmp_reject "no source URL in BUILD-INFO" "no source URL" "sed -e '/^source-urls=/d' \"\$n/third_party/gmp/BUILD-INFO\" > \"\$lc_tmp/bi\"; mv \"\$lc_tmp/bi\" \"\$n/third_party/gmp/BUILD-INFO\""
gmp_reject "another GMP version in BUILD-INFO" "BUILD-INFO says version" "sed -e 's/^version=.*/version=6.2.1/' \"\$n/third_party/gmp/BUILD-INFO\" > \"\$lc_tmp/bi\"; mv \"\$lc_tmp/bi\" \"\$n/third_party/gmp/BUILD-INFO\""
gmp_reject "an SBOM saying GMP is linked statically" "linked dynamically" 'gmp_sbom "$n" "c.properties.find(p=>p.name===\"domainc:linking\").value=\"static\""'
gmp_reject "an SBOM with another GMP license" "gives GMP the license" 'gmp_sbom "$n" "c.licenses=[{license:{id:\"MIT\"}}]"'
gmp_reject "an SBOM with another GMP version" "gives GMP version" 'gmp_sbom "$n" "c.version=\"6.2.1\""'
gmp_reject "an SBOM without the GMP source tarball" "source tarball" 'gmp_sbom "$n" "c.externalReferences=[]"'
# #304: the SBOM is written by node (JSON.stringify), so values with quotes,
# backslashes, "$" and backquotes stay valid JSON and are kept as they are
odd='1.0"x\y$HOME`id`'
SBOM_VERSION="$odd" SBOM_LEAN_VER="$odd" SBOM_LEAN_PIN="$odd" SBOM_GMP_VER="$odd" SBOM_GMP_LIB="$odd" \
  SBOM_GMP_LIB_SHA="$odd" SBOM_GMP_SRC_SHA="$odd" SBOM_GOVER="$odd" node scripts/sbom.js > "$lc_tmp/odd.json"
node -e 'const s=JSON.parse(require("fs").readFileSync(process.argv[1],"utf8")),v=process.argv[2],g=s.components.find(c=>c.name.startsWith("GNU MP"));
const ok=s.metadata.component.version===v&&g.version===v&&g.hashes[0].content===v&&g.externalReferences[0].hashes[0].content===v
  &&g.properties.find(p=>p.name==="domainc:bundled-file").value==="compiler/.lake/gmp/lib/"+v
  &&s.components.find(c=>c.name==="go standard library").purl==="pkg:golang/std@"+v
  &&s.properties.find(p=>p.name==="domainc:runtime-requirement").value==="Lean toolchain "+v+" via elan (not bundled)";
if(!ok){console.error("sbom.js changed a value with quotes, backslashes or $");process.exit(1)}' "$lc_tmp/odd.json" "$odd"
echo "sbom.js keeps values with quotes, backslashes, \$ and backquotes as they are"
if SBOM_VERSION=1 node scripts/sbom.js > /dev/null 2>&1; then echo "sbom.js wrote an SBOM with values missing"; exit 1; fi
echo "sbom.js refuses to write an SBOM with values missing"
rm -rf "$lc_tmp"

echo "== install smoke (relocated install, no repo paths; the package built first)"
scripts/install-smoke.sh "$archive" | tail -1
# #264: the checksum is what refuses a changed archive. One byte appended
# leaves the gzip stream readable (tar only warns), so the install must stop
# at the checksum, before extracting anything.
ck_tmp="$(mktemp -d)"
cp "$archive" "$archive.sha256" "$ck_tmp/"
printf 'x' >> "$ck_tmp/$(basename "$archive")"
if scripts/install-smoke.sh "$ck_tmp/$(basename "$archive")" > "$ck_tmp/out" 2>&1; then echo "install smoke accepted a changed archive"; exit 1; fi
grep -q 'did NOT match' "$ck_tmp/out" || { cat "$ck_tmp/out"; echo "install smoke failed on a changed archive, but not at the checksum"; exit 1; }
echo "install smoke refuses a changed archive (checksum mismatch)"
rm -rf "$ck_tmp"

echo "== user projects from the package (examples/approval, examples/reservation)"
# METRICS: timings, testgen cases and generated lines of both domains (#176)
smoke_out="$(scripts/user-smoke.sh "$archive")" || { echo "$smoke_out" | tail -20; echo "user smoke failed"; exit 1; }
echo "$smoke_out" | grep -E '^(METRICS|USER SMOKE OK)'


echo "ALL CHECKS PASSED"
