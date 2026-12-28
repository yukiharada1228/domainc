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

echo "== domainc check (audit of registered entry)"
go build -o bin/domainc ./cmd/domainc
DOMAINC_COMPILER_DIR="$root/compiler" bin/domainc check --entry Domain.Order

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

echo "== README quickstart (clean demo dir)"
scripts/readme-smoke.sh | tail -1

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
