#!/usr/bin/env bash
# Verifies the dependency/license facts stated in docs/security/licenses.md,
# and the SBOM shipped in a package against what the package really holds.
# Argument: the package's top directory (dist/domainc-<version>-<os>-<arch>,
# or the same directory extracted from the archive).
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
pkg="$(cd "${1:?usage: license-check.sh <package dir>}" && pwd)"
cd "$root"
mods="$(go list -m all)"
[ "$mods" = "github.com/yukiharada1228/domainc" ] || { echo "unexpected Go module dependencies:"; echo "$mods"; exit 1; }
sysroot="$(cd compiler && lean --print-prefix)"
grep -q "Apache License" "$sysroot/LICENSE" 2>/dev/null || grep -rqs "Apache License" "$sysroot/share" || { echo "cannot confirm Lean license"; exit 1; }
node -e 'const p=require("./tests/ts/node_modules/typescript/package.json"); if (p.license!=="Apache-2.0") { console.error(p.license); process.exit(1) }'
node -e 'const l=require("./tests/ts/package-lock.json"); const pk=Object.keys(l.packages).filter(k=>k); if (pk.join()!=="node_modules/typescript") { console.error(pk); process.exit(1) }'
# #278: domainc is Apache-2.0 (ADR-0001, owner approval 2026-12-17). The
# LICENSE file, the copy in the package and the SBOM must all say so.
grep -q "Apache License" LICENSE && grep -q "Version 2.0, January 2004" LICENSE || { echo "license-check: LICENSE is not the Apache License 2.0"; exit 1; }
cmp -s LICENSE "$pkg/LICENSE" || { echo "license-check: the package's LICENSE differs from the repository's"; exit 1; }

# #263: the SBOM in the package. Statically linked libraries are read from
# the packaged worker's symbols; nm's output is captured first (a pipe into
# `grep -q` under pipefail failed by SIGPIPE, so the check never fired).
w="$pkg/compiler/.lake/build/bin/domainc-worker"
[ -x "$w" ] || { echo "license-check: $w is not in the package"; exit 1; }
[ -f "$pkg/sbom.cdx.json" ] || { echo "license-check: $pkg/sbom.cdx.json is not in the package"; exit 1; }
# #293: only symbols the worker defines (GMP's are now undefined: imported
# from the bundled shared library, checked by scripts/gmp-check.sh)
if [ "$(uname -s)" = Darwin ]; then syms="$(nm -U "$w" 2>/dev/null)"; else syms="$(nm --defined-only "$w" 2>/dev/null)"; fi || { echo "license-check: nm failed on $w"; exit 1; }
linked=""
for pair in "_uv_:libuv" "_mi_:mimalloc"; do
  sym="${pair%%:*}"; name="${pair#*:}"
  if grep -q -- "$sym" <<<"$syms"; then linked="$linked$name"$'\n'; fi
done
[ -n "$linked" ] || { echo "license-check: no statically linked library found in $w (nm output unexpected)"; exit 1; }
version="$(sed -n 's/^const Version = "\(.*\)"/\1/p' internal/cli/cli.go)"
lean_pin="$(cat compiler/lean-toolchain)"
LINKED="$linked" VERSION="$version" LEAN="${lean_pin##*:v}" GOVER="$(go env GOVERSION)" \
node -e '
const fs = require("fs");
let s;
try { s = JSON.parse(fs.readFileSync(process.argv[1], "utf8")); }
catch (e) { console.error("license-check: sbom.cdx.json is not valid JSON: " + e.message); process.exit(1); }
const fail = m => { console.error("license-check: SBOM " + m); process.exit(1); };
if (s.bomFormat !== "CycloneDX" || s.specVersion !== "1.5") fail("is not CycloneDX 1.5");
const top = (s.metadata || {}).component || {};
if (top.name !== "domainc" || top.version !== process.env.VERSION) fail("names domainc " + top.version + ", the CLI is " + process.env.VERSION);
const topLic = (top.licenses || []).map(l => (l.license || {}).id);
if (topLic.length !== 1 || topLic[0] !== "Apache-2.0") fail("gives domainc the license " + JSON.stringify(topLic) + ", not Apache-2.0 (ADR-0001)");
const comps = s.components || [];
const find = p => comps.find(c => typeof c.name === "string" && c.name.startsWith(p));
const lic = c => (c.licenses || []).length > 0;
const lean = find("lean4");
if (!lean || lean.version !== process.env.LEAN || !lic(lean)) fail("lean4 component missing, without a license, or not version " + process.env.LEAN);
const go = find("go standard library");
if (!go || go.version !== process.env.GOVER || !lic(go)) fail("go standard library missing, without a license, or not version " + process.env.GOVER);
for (const name of process.env.LINKED.split("\n").filter(Boolean)) {
  const c = find(name);
  if (!c || !lic(c)) fail("does not list " + name + " (with a license), which the worker links statically");
}
const gmp = find("GNU MP");
if (!gmp || !lic(gmp)) fail("does not list GNU MP (with a license), which the worker links dynamically");
' "$pkg/sbom.cdx.json"
# #293: GMP linked dynamically, bundled, replaceable; its notice and SBOM entry
scripts/gmp-check.sh "$pkg"
echo "LICENSE CHECK OK (domainc: Apache-2.0 in LICENSE, package and SBOM; Go deps: none; Lean: Apache-2.0; SBOM matches the package: statically linked: $(paste -sd, - <<<"${linked%$'\n'}"); GMP: dynamic (gmp-check); TypeScript (test-only): Apache-2.0)"
