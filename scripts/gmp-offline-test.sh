#!/usr/bin/env bash
# #321: GMP when its mirrors cannot be reached. curl is replaced (on PATH) by
# one that fails for GMP's mirrors, as when both are down. Each case runs a
# copy of scripts/gmp-build.sh in its own directory (gmp-build removes
# compiler/.lake/gmp before a build, so never in this tree).
#   usage: scripts/gmp-offline-test.sh            # the fast cases
#          scripts/gmp-offline-test.sh --smoke    # also the README quickstart, offline
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
DOMAINC_REAL_CURL="$(command -v curl)"; export DOMAINC_REAL_CURL
mkdir "$tmp/bin"
cat > "$tmp/bin/curl" <<'SHIM'
#!/usr/bin/env bash
for a in "$@"; do
  case "$a" in https://gmplib.org/*|https://ftp.gnu.org/*) echo "curl (test): $a unreachable" >&2; exit 7 ;; esac
done
exec "$DOMAINC_REAL_CURL" "$@"
SHIM
chmod +x "$tmp/bin/curl"
export PATH="$tmp/bin:$PATH"
unset DOMAINC_GMP_TARBALL
n=0
copy() { rm -rf "$tmp/r"; mkdir -p "$tmp/r/scripts/gmp"; cp "$root/scripts/gmp-build.sh" "$tmp/r/scripts/"; cp "$root/scripts/gmp/glibc-compat.h" "$tmp/r/scripts/gmp/"; }
expect_fail() { # <what> <message> <command>
  copy
  if (cd "$tmp/r" && eval "$3") > "$tmp/out" 2>&1; then cat "$tmp/out"; echo "FAIL: $1 succeeded"; exit 1; fi
  grep -qF -- "$2" "$tmp/out" || { cat "$tmp/out"; echo "FAIL: $1 failed, but not with: $2"; exit 1; }
  echo "ok: $1"; n=$((n+1))
}

# nothing on the machine: the download is tried and fails (the shim works)
expect_fail "no local GMP, mirrors down" "could not download" 'scripts/gmp-build.sh'
# a local tarball that is not GMP's: refused by the SHA-256 check, as a download is
printf 'not gmp\n' > "$tmp/bad.tar.xz"
expect_fail "a local tarball with another SHA-256" "expected a3c2b8" "DOMAINC_GMP_TARBALL='$tmp/bad.tar.xz' scripts/gmp-build.sh"
expect_fail "DOMAINC_GMP_TARBALL naming no file" "is not a file" "DOMAINC_GMP_TARBALL='$tmp/none' scripts/gmp-build.sh"
# the main tree's build, copied to another directory, is up to date there
# (the stamp has no absolute path): no download
if [ -f "$root/compiler/.lake/gmp/stamp" ]; then
  copy; mkdir -p "$tmp/r/compiler/.lake"; cp -R "$root/compiler/.lake/gmp" "$tmp/r/compiler/.lake/gmp"
  (cd "$tmp/r" && scripts/gmp-build.sh) > "$tmp/out" 2>&1 || { cat "$tmp/out"; echo "FAIL: the main tree's GMP build is not reused in a copy"; exit 1; }
  grep -q "up to date" "$tmp/out" || { cat "$tmp/out"; echo "FAIL: the copy rebuilt GMP"; exit 1; }
  echo "ok: the main tree's GMP build is reused, mirrors down"; n=$((n+1))
else
  echo "FAIL: no GMP build in the main tree (run scripts/gmp-build.sh first)"; exit 1
fi
if [ "${1-}" = --smoke ]; then
  "$root/scripts/readme-smoke.sh" | tail -1
  echo "ok: README quickstart with GMP's mirrors down"; n=$((n+1))
fi
echo "GMP OFFLINE OK ($n cases)"
