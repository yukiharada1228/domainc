#!/usr/bin/env bash
# Executes the README quickstart block verbatim in a CLEAN copy of the
# working tree (tracked + untracked-not-ignored files only: no .lake build,
# no node_modules), then runs the generated fixtures on the generated code.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$root"
git ls-files -co --exclude-standard -z | rsync -a --from0 --files-from=- ./ "$tmp/repo/"
cd "$tmp/repo"
test ! -e compiler/.lake && test ! -e tests/ts/node_modules
# #321: the README's scripts/gmp-build.sh runs as written, but on GMP this
# machine already has, so the stage does not fail when GMP's mirrors are
# down: the tarball the main tree downloaded (built again here, after the
# same SHA-256 check), else the main tree's build (gmp-build checks its
# stamp). Only with neither is GMP downloaded.
gmp_tarball="$root/compiler/.lake/gmp-src/gmp-$(sed -n 's/^version="\(.*\)"$/\1/p' "$root/scripts/gmp-build.sh").tar.xz"
if [ -f "$gmp_tarball" ]; then
  export DOMAINC_GMP_TARBALL="$gmp_tarball"; echo "readme-smoke: GMP from the main tree's tarball" >&2
elif [ -f "$root/compiler/.lake/gmp/stamp" ]; then
  mkdir -p compiler/.lake && cp -R "$root/compiler/.lake/gmp" compiler/.lake/gmp; echo "readme-smoke: GMP from the main tree's build" >&2
else
  echo "readme-smoke: no GMP on this machine, so it is downloaded" >&2
fi
block="$(awk '/<!-- quickstart:begin -->/{f=1;next} /<!-- quickstart:end -->/{f=0} f' README.md | sed '/^```/d')"
[ -n "$block" ] || { echo "quickstart block not found"; exit 1; }
bash -euo pipefail -c "$block"
test -f demo/generated/account.ts
test -f demo/generated/domainc-manifest.json
test -f demo/fixtures/account.fixtures.json
test -f demo/generated-expense/expense.ts
# #80: the verified backend must reach ir=verified from the README build alone
grep -q '"ir": *"verified"' demo/generated-bank/domainc-manifest.json || { echo "Bank ir is not verified after the README build"; cat demo/generated-bank/domainc-manifest.json; exit 1; }
grep -q '"emission": *"not_verified"' demo/generated-bank/domainc-manifest.json || { echo "emission must stay not_verified"; exit 1; }
if grep -qE '^import |require\(' demo/generated/account.ts; then echo "generated code has imports"; exit 1; fi
# #245: a project-side domain (imports DomainC.Model.DecideOk and
# DataDecider, as user specs do) from the README build alone
cp -R examples/approval demo-approval
rm -rf demo-approval/.domainc demo-approval/app/generated demo-approval/app/dist demo-approval/fixtures
(cd demo-approval && ../bin/domainc check >/dev/null && ../bin/domainc generate --backend verified --out gen >/dev/null) || { echo "a project-side domain fails after the README build"; exit 1; }
grep -q '"ir": *"verified"' demo-approval/gen/domainc-manifest.json || { echo "project-side domain: ir is not verified after the README build"; cat demo-approval/gen/domainc-manifest.json; exit 1; }
# run the generated fixtures on the generated code (test tooling from the main tree)
tsc="$root/tests/ts/node_modules/.bin/tsc"
printf '{"extends": "%s/tests/ts/tsconfig.json", "compilerOptions": {"outDir": "js", "rootDir": "generated"}, "include": ["generated/*.ts"]}' "$root" > demo/tsconfig.json
(cd demo && "$tsc" -p tsconfig.json)
out="$(node "$root/tests/differential/fixture_runner.mjs" demo/js/account.js demo/fixtures/account.fixtures.json)"
echo "$out" | grep -q '"failures":\[\]' || { echo "fixtures failed: $out"; exit 1; }
echo "README QUICKSTART OK (clean tree; fixtures: $(echo "$out" | sed 's/.*"total":\([0-9]*\).*/\1/') cases)"
