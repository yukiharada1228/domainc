#!/usr/bin/env bash
# Builds a relocatable archive for the current platform:
#   dist/domainc-<version>-<os>-<arch>.tar.gz  (+ .tar.gz.sha256 beside it, SBOM inside)
# Nothing is published or signed (signing/channels: owner decision, ADR-0007).
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
version="$(sed -n 's/^const Version = "\(.*\)"/\1/p' internal/cli/cli.go)"
os="$(uname -s | tr '[:upper:]' '[:lower:]')"
arch="$(uname -m)"
name="domainc-${version}-${os}-${arch}"
lean_pin="$(cat compiler/lean-toolchain)"
lean_ver="${lean_pin##*:v}"

# #239: the worker and the DomainC library users import (DomainC.Model.DecideOk,
# ...): the worker alone does not build every module of the library
# ADR-0061: the shared GMP the worker links to (built before lake build)
scripts/gmp-build.sh >&2
(cd compiler && lake build DomainC domainc-worker >/dev/null)
CGO_ENABLED=0 go build -trimpath -ldflags "-s -w -buildid=" -o bin/domainc ./cmd/domainc

stage="dist/$name"
rm -rf "$stage" "dist/$name.tar.gz"
mkdir -p "$stage/bin" "$stage/compiler/.lake/build/bin" "$stage/compiler/.lake/build/lib"
cp bin/domainc "$stage/bin/"
cp compiler/.lake/build/bin/domainc-worker "$stage/compiler/.lake/build/bin/"
cp -R compiler/.lake/build/lib/lean "$stage/compiler/.lake/build/lib/"
# ADR-0061: the worker loads GMP from ../../gmp/lib (rpath); the file itself
# is copied (the name the dynamic loader asks for), not the link-time symlink
if [ "$os" = darwin ]; then gmp_lib=libgmp.10.dylib; else gmp_lib=libgmp.so.10; fi
mkdir -p "$stage/compiler/.lake/gmp/lib"
cp -L "compiler/.lake/gmp/lib/$gmp_lib" "$stage/compiler/.lake/gmp/lib/"
# sources (verify re-elaborates them; stale-build check hashes them)
(cd compiler && git ls-files -co --exclude-standard -- '*.lean' lakefile.toml lean-toolchain lake-manifest.json) |
  while read -r f; do mkdir -p "$stage/compiler/$(dirname "$f")"; cp "compiler/$f" "$stage/compiler/$f"; done
git ls-files -co --exclude-standard -- examples | while read -r f; do mkdir -p "$stage/$(dirname "$f")"; cp "$f" "$stage/$f"; done
cp LICENSE README.md SECURITY.md "$stage/"
# third-party notices of the Lean toolchain (GMP, libuv, mimalloc, LLVM, ...)
cp "$(cd compiler && lean --print-prefix)/LICENSES" "$stage/THIRD_PARTY_LICENSES"
# #150: every tracked document (README links into guide, proof recipe, ADRs)
git ls-files -co --exclude-standard -- docs | while read -r f; do mkdir -p "$stage/$(dirname "$f")"; cp "$f" "$stage/$f"; done

# SBOM (CycloneDX 1.5, no timestamps)
gover="$(go env GOVERSION)"
cat > "$stage/sbom.cdx.json" <<JSON
{
  "bomFormat": "CycloneDX",
  "specVersion": "1.5",
  "version": 1,
  "metadata": {
    "component": { "type": "application", "name": "domainc", "version": "$version",
                   "licenses": [ { "license": { "id": "Apache-2.0" } } ] }
  },
  "components": [
    { "type": "library", "name": "lean4 (runtime statically linked into domainc-worker; .olean libraries)",
      "version": "$lean_ver", "purl": "pkg:github/leanprover/lean4@v$lean_ver",
      "licenses": [ { "license": { "id": "Apache-2.0" } } ] },
    { "type": "library", "name": "GNU MP (GMP), dynamically linked, bundled in compiler/.lake/gmp/lib (ADR-0061)", "version": "6.3.0",
      "licenses": [ { "expression": "LGPL-3.0-or-later OR GPL-2.0-or-later" } ] },
    { "type": "library", "name": "libuv, statically linked via the Lean runtime",
      "licenses": [ { "license": { "id": "MIT" } } ] },
    { "type": "library", "name": "mimalloc, statically linked via the Lean runtime",
      "licenses": [ { "license": { "id": "MIT" } } ] },
    { "type": "library", "name": "go standard library", "version": "$gover",
      "purl": "pkg:golang/std@$gover", "licenses": [ { "license": { "id": "BSD-3-Clause" } } ] }
  ],
  "properties": [
    { "name": "domainc:go-module-dependencies", "value": "none" },
    { "name": "domainc:runtime-requirement", "value": "Lean toolchain $lean_pin via elan (not bundled)" },
    { "name": "domainc:generated-code-dependencies", "value": "none" }
  ]
}
JSON
# #239: refuse a package whose DomainC library is incomplete
scripts/package-check.sh "$stage" >&2
(cd dist && tar -czf "$name.tar.gz" "$name" && shasum -a 256 "$name.tar.gz" > "$name.tar.gz.sha256")
echo "dist/$name.tar.gz"
