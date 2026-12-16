#!/usr/bin/env bash
# Verifies the dependency/license facts stated in docs/security/licenses.md.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
mods="$(go list -m all)"
[ "$mods" = "github.com/yukiharada1228/domainc" ] || { echo "unexpected Go module dependencies:"; echo "$mods"; exit 1; }
sysroot="$(cd compiler && lean --print-prefix)"
grep -q "Apache License" "$sysroot/LICENSE" 2>/dev/null || grep -rqs "Apache License" "$sysroot/share" || { echo "cannot confirm Lean license"; exit 1; }
node -e 'const p=require("./tests/ts/node_modules/typescript/package.json"); if (p.license!=="Apache-2.0") { console.error(p.license); process.exit(1) }'
node -e 'const l=require("./tests/ts/package-lock.json"); const pk=Object.keys(l.packages).filter(k=>k); if (pk.join()!=="node_modules/typescript") { console.error(pk); process.exit(1) }'
grep -q "Apache License" LICENSE
echo "LICENSE CHECK OK (Go deps: none; Lean: Apache-2.0; TypeScript (test-only): Apache-2.0)"
