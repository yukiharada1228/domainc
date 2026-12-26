#!/usr/bin/env bash
# #239: a package must hold the compiled library its users import. For every
# Lean source of the DomainC library in the package (compiler/DomainC.lean and
# compiler/DomainC/**/*.lean), the matching .olean must be there too.
# Argument: the package's top directory (dist/domainc-<version>-<os>-<arch>).
set -euo pipefail
stage="$1"
c="$stage/compiler"
[ -f "$c/DomainC.lean" ] || { echo "package-check: $c/DomainC.lean missing"; exit 1; }
missing=0
n=0
while read -r src; do
  m="${src%.lean}"
  n=$((n + 1))
  if [ ! -f "$c/.lake/build/lib/lean/$m.olean" ]; then
    echo "package-check: no .olean for ${m//\//.}"
    missing=$((missing + 1))
  fi
done < <(cd "$c" && { echo DomainC.lean; find DomainC -name '*.lean'; } | sort)
[ "$missing" -eq 0 ] || { echo "package-check: $missing of $n DomainC modules lack their .olean"; exit 1; }
echo "package-check: all $n DomainC modules have their .olean"
