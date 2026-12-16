#!/usr/bin/env bash
# Executes the README quickstart block verbatim from the repository root.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
block="$(awk '/<!-- quickstart:begin -->/{f=1;next} /<!-- quickstart:end -->/{f=0} f' README.md | sed '/^```/d')"
[ -n "$block" ] || { echo "quickstart block not found"; exit 1; }
echo "$block"
bash -euo pipefail -c "$block"
test -f demo/generated/account.ts
test -f demo/generated/domainc-manifest.json
test -f demo/fixtures/account.fixtures.json
test -f demo/generated-expense/expense.ts
if grep -qE '^import |require\(' demo/generated/account.ts; then echo "generated code has imports"; exit 1; fi
rm -rf demo
echo "README QUICKSTART OK"
