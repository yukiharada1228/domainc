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
# statically linked libraries of the worker must appear in the SBOM template
# (#247: the worker must be built; without it this check used to be skipped
# silently)
w=compiler/.lake/build/bin/domainc-worker
[ -x "$w" ] || { echo "license-check: $w is not built (cd compiler && lake build)"; exit 1; }
for pair in "gmp:GNU MP" "_uv_:libuv" "_mi_:mimalloc"; do
  sym="${pair%%:*}"; name="${pair#*:}"
  if nm "$w" 2>/dev/null | grep -q "$sym" && ! grep -q "$name" scripts/package.sh; then
    echo "worker links $name but the SBOM does not list it"; exit 1
  fi
done
echo "LICENSE CHECK OK (Go deps: none; Lean: Apache-2.0; statically linked: GMP (LGPL-3.0+/GPL-2.0+), libuv (MIT), mimalloc (MIT); TypeScript (test-only): Apache-2.0)"
