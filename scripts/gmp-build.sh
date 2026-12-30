#!/usr/bin/env bash
# ADR-0061: builds GNU MP as a shared library into compiler/.lake/gmp/, for
# domainc-worker to link dynamically (LGPL: users can replace the library).
# Run before `lake build`. The tarball is pinned by version and SHA-256; a
# build with the same tarball and settings is kept (compiler/.lake/gmp/stamp).
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
version="6.3.0"
sha256="a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898"
tarball="gmp-$version.tar.xz"
urls=("https://gmplib.org/download/gmp/$tarball" "https://ftp.gnu.org/gnu/gmp/$tarball")
prefix="$root/compiler/.lake/gmp"
src="$root/compiler/.lake/gmp-src"
os="$(uname -s)"
case "$os" in
  # macOS: the oldest the Lean toolchain's own binaries support (minos 11.0),
  # not the version of the machine that builds
  Darwin) lib="libgmp.10.dylib"; cppflags=""; export MACOSX_DEPLOYMENT_TARGET=11.0 ;;
  Linux) lib="libgmp.so.10"; cppflags="-include $root/scripts/gmp/glibc-compat.h" ;;
  *) echo "gmp-build: unsupported OS $os" >&2; exit 1 ;;
esac
case "$prefix" in *" "*) echo "gmp-build: GMP's libtool cannot install into a path with spaces: $prefix" >&2; exit 1 ;; esac
# GMP 6.3.0's configure tests are not valid C23 (the default of GCC 15):
# compile GMP as C17 with GNU extensions on every OS
cc="${CC:-cc} -std=gnu17"
# #307: reproducible library: GMP is configured for a fixed prefix (the
# install name the linker hashes into the macOS LC_UUID) and installed into
# $prefix with DESTDIR; paths under $root are mapped away from the objects
fixed_prefix="/domainc-gmp"
cppflags="-ffile-prefix-map=$root=. $cppflags"
settings="gmp $version build-info[1] repro[1] sha256 $sha256 os $os shared-only generic-cpu cc[$cc] macos-min[${MACOSX_DEPLOYMENT_TARGET:-}] cppflags[$(sed "s|$root|ROOT|g" <<<"$cppflags")] compat[$(shasum -a 256 "$root/scripts/gmp/glibc-compat.h" | cut -d' ' -f1)]"
if [ -f "$prefix/stamp" ] && [ "$(cat "$prefix/stamp")" = "$settings" ] && [ -f "$prefix/lib/$lib" ] && [ -f "$prefix/share/gmp/BUILD-INFO" ]; then
  echo "gmp-build: up to date ($prefix/lib/$lib)"; exit 0
fi

rm -rf "$prefix" "$src"
mkdir -p "$src"
ok=""
# #321: a tarball already on this machine (DOMAINC_GMP_TARBALL) is used in
# place of the download; it is checked against the same SHA-256 below
if [ -n "${DOMAINC_GMP_TARBALL-}" ]; then
  [ -f "$DOMAINC_GMP_TARBALL" ] || { echo "gmp-build: DOMAINC_GMP_TARBALL=$DOMAINC_GMP_TARBALL is not a file" >&2; exit 1; }
  cp "$DOMAINC_GMP_TARBALL" "$src/$tarball"; ok="$DOMAINC_GMP_TARBALL"
fi
for u in "${urls[@]}"; do
  [ -z "$ok" ] || break
  # bounded: a mirror that accepts the connection and then stalls must not
  # hold the build (gmplib.org did, for 40 minutes); the next one is tried
  if curl -sSfL --retry 2 --connect-timeout 20 --max-time 300 -o "$src/$tarball" "$u"; then ok="$u"; break; fi
  echo "gmp-build: $u failed, trying the next source" >&2
done
[ -n "$ok" ] || { echo "gmp-build: could not download $tarball" >&2; exit 1; }
got="$(shasum -a 256 "$src/$tarball" | cut -d' ' -f1)"
[ "$got" = "$sha256" ] || { echo "gmp-build: $tarball from $ok has SHA-256 $got, expected $sha256" >&2; exit 1; }
tar -xJf "$src/$tarball" -C "$src"
cd "$src/gmp-$version"
# generic CPU: tuned for no particular machine (the library is redistributed)
host="$(sh configfsf.guess)"
jobs="$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)"
log="$src/build.log"
{
  ./configure --host="$host" --build="$host" --prefix="$fixed_prefix" --enable-shared --disable-static CC="$cc" CPPFLAGS="$cppflags" &&
  make -j"$jobs" && make -j"$jobs" check && make install DESTDIR="$src/destdir"
} >"$log" 2>&1 || { tail -40 "$log" >&2; [ -f config.log ] && { echo "--- config.log (errors)" >&2; grep -n -B3 -A8 "error:" config.log | tail -80 >&2; }; echo "gmp-build: GMP build failed (log: $log)" >&2; exit 1; }
mkdir -p "$prefix" && cp -R "$src/destdir$fixed_prefix/." "$prefix/"
if [ "$os" = Darwin ]; then
  install_name_tool -id "@rpath/$lib" "$prefix/lib/$lib"
fi
# The worker links this file by name (lakefile.toml): naming the library
# itself, not -lgmp, so the Lean toolchain's static libgmp.a is never used.
ln -sf "$lib" "$prefix/lib/libgmp-domainc-link"
mkdir -p "$prefix/share/gmp"
cp COPYING.LESSERv3 COPYINGv3 COPYINGv2 "$prefix/share/gmp/"
# #292: what the package says about this build (copied into the package
# with scripts/gmp/NOTICE.md; license-check compares it with this script)
{
  printf 'name=GNU MP (GMP)\n'
  printf 'version=%s\n' "$version"
  printf 'license=LGPL-3.0-or-later OR GPL-2.0-or-later\n'
  printf 'source=%s\n' "$tarball"
  printf 'source-sha256=%s\n' "$sha256"
  printf 'source-urls=%s\n' "${urls[*]}"
  printf 'source-modified=no\n'
  printf 'library=%s\n' "$lib"
  printf 'linking=dynamic\n'
  [ "$os" = Darwin ] && printf 'macos-deployment-target=%s\n' "$MACOSX_DEPLOYMENT_TARGET"
  printf 'configure=--host=%s --build=%s --enable-shared --disable-static CC="%s" CPPFLAGS="%s"\n' "$host" "$host" "$cc" "$(sed -e "s|=$root=|=ROOT=|g" -e "s|$root/||g" <<<"$cppflags")"
} > "$prefix/share/gmp/BUILD-INFO"
printf '%s\n' "$settings" > "$prefix/stamp"
echo "gmp-build: built $prefix/lib/$lib (GMP $version, from $ok)"
