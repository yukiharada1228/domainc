#!/usr/bin/env bash
# Installs a package archive into a fresh directory and runs the CLI from
# there (no repository paths), from doctor to generation and fixtures.
set -euo pipefail
archive="$1"
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
(cd "$(dirname "$archive")" && shasum -a 256 -c "$(basename "$archive").sha256")
# the same file with sha256sum, which docs/distribution.md gives for Linux
# (a minimal Linux has no shasum, which comes with perl); CI's Ubuntu has it
if command -v sha256sum >/dev/null; then
  (cd "$(dirname "$archive")" && sha256sum -c "$(basename "$archive").sha256")
elif [ "$(uname -s)" = Linux ]; then
  echo "install-smoke: no sha256sum on Linux"; exit 1
fi
tar -xzf "$archive" -C "$tmp"
inst="$(echo "$tmp"/domainc-*)"
unset DOMAINC_COMPILER_DIR DOMAINC_WORKER_NAME
mkdir "$tmp/project" && cd "$tmp/project"
# No --compiler-dir: the CLI finds compiler/ beside its real executable
# (ADR-0039), also when invoked through a symlink on PATH.
mkdir "$tmp/path" && ln -s "$inst/bin/domainc" "$tmp/path/domainc"
PATH="$tmp/path:$PATH" domainc init --entry Domain.Account
! grep -q '^dir = ".*compiler' domainc.toml || { echo "init must not pin compiler.dir"; cat domainc.toml; exit 1; }
PATH="$tmp/path:$PATH" domainc doctor
"$inst/bin/domainc" doctor
"$inst/bin/domainc" check
"$inst/bin/domainc" verify
"$inst/bin/domainc" generate --out generated
"$inst/bin/domainc" testgen
for e in Domain.Order Domain.Expense Domain.OrderES; do
  "$inst/bin/domainc" check --entry "$e" >/dev/null
  "$inst/bin/domainc" generate --entry "$e" --out "gen-${e#Domain.}" >/dev/null
done
"$inst/bin/domainc" explore --entry Domain.Expense >/dev/null
printf '{"extends": "%s/tests/ts/tsconfig.json", "compilerOptions": {"outDir": "js", "rootDir": "generated"}, "include": ["generated/*.ts"]}' "$root" > tsconfig.json
"$root/tests/ts/node_modules/.bin/tsc" -p tsconfig.json
out="$(node "$root/tests/differential/fixture_runner.mjs" js/account.js fixtures/account.fixtures.json)"
echo "$out" | grep -q '"failures":\[\]' || { echo "fixtures failed: $out"; exit 1; }
grep -q '"model": "verified"' generated/domainc-manifest.json
# #150: relative links in the packaged README resolve inside the package
grep -oE '\]\([^)]+\)' "$inst/README.md" | sed 's/^](//; s/)$//; s/#.*//' | grep -v '://' | grep -v '^$' | sort -u | while read -r f; do
  [ -e "$inst/$f" ] || { echo "README link missing from the package: $f"; exit 1; }
done
# #150: "start from an installed package": a project-side domain in a fresh
# directory, from the packaged example only (no repository paths)
mkdir "$tmp/userproj" && cd "$tmp/userproj"
cp -R "$inst/examples/booking/spec" "$inst/examples/booking/domainc.toml" .
PATH="$tmp/path:$PATH" domainc verify --entry Booking >/dev/null
PATH="$tmp/path:$PATH" domainc generate --entry Booking --backend verified --out gen >/dev/null
grep -q '"ir": "verified"' gen/domainc-manifest.json || { echo "project-side domain from the package: ir not verified"; cat gen/domainc-manifest.json; exit 1; }
echo "INSTALL SMOKE OK ($(basename "$archive"))"
