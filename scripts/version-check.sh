#!/usr/bin/env bash
# One version everywhere it is written: the CLI (internal/cli/cli.go, which
# names the package and must match the release tag), the compiler package
# (compiler/lakefile.toml), the version the worker reports
# (compiler/DomainC/Protocol/V1.lean) and the archive names in README.md.
#   usage: scripts/version-check.sh [root]     (default: this repository)
set -euo pipefail
root="${1:-$(cd "$(dirname "$0")/.." && pwd)}"
cli="$(sed -n 's/^const Version = "\(.*\)"$/\1/p' "$root/internal/cli/cli.go")"
[ -n "$cli" ] || { echo "version-check: no Version in internal/cli/cli.go"; exit 1; }
bad=0
lake="$(sed -n 's/^version = "\(.*\)"$/\1/p' "$root/compiler/lakefile.toml")"
[ "$lake" = "$cli" ] || { echo "version-check: compiler/lakefile.toml says ${lake:-nothing}, the CLI $cli"; bad=1; }
worker="$(sed -n 's/^def compilerVersion : String := "\(.*\)"$/\1/p' "$root/compiler/DomainC/Protocol/V1.lean")"
[ "$worker" = "$cli" ] || { echo "version-check: compiler/DomainC/Protocol/V1.lean says ${worker:-nothing}, the CLI $cli"; bad=1; }
readme="$(grep -o 'domainc-[0-9][0-9.]*[0-9]-' "$root/README.md" | sort -u)"
[ -n "$readme" ] || { echo "version-check: README.md names no archive"; bad=1; }
for r in $readme; do
  [ "$r" = "domainc-$cli-" ] || { echo "version-check: README.md names ${r}..., the CLI is $cli"; bad=1; }
done
[ "$bad" = 0 ] || exit 1
echo "version-check: $cli everywhere"
