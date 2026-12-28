#!/usr/bin/env bash
# #293 (ADR-0061): checks that a package meets what domainc does for GMP's
# LGPL: the worker links GMP dynamically, loads the bundled library, and a
# replaced library is the one loaded; the license texts, NOTICE.md and
# BUILD-INFO are there and agree with scripts/gmp-build.sh; the SBOM's GMP
# entry describes the bundled file. Called by scripts/license-check.sh.
# Argument: the package's top directory.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
pkg="$(cd "${1:?usage: gmp-check.sh <package dir>}" && pwd)"
fail() { echo "gmp-check: $*" >&2; exit 1; }
case "$(uname -s)" in
  Darwin) os=darwin; lib=libgmp.10.dylib ;;
  Linux) os=linux; lib=libgmp.so.10 ;;
  *) fail "unsupported OS $(uname -s)" ;;
esac
w="$pkg/compiler/.lake/build/bin/domainc-worker"
bundled="$pkg/compiler/.lake/gmp/lib/$lib"
[ -x "$w" ] || fail "$w is not in the package"
[ -f "$bundled" ] && [ ! -L "$bundled" ] || fail "the bundled GMP library $bundled is missing (or a symlink)"

# 1. no GMP in the worker itself (symbols it defines; nm output captured
# first, see license-check.sh)
if [ "$os" = darwin ]; then defined="$(nm -U "$w" 2>/dev/null)" || fail "nm failed on $w"
else defined="$(nm --defined-only "$w" 2>/dev/null)" || fail "nm failed on $w"; fi
[ -n "$defined" ] || fail "nm listed no symbols defined in $w"
if grep -q -- '__gmp' <<<"$defined"; then fail "the worker defines GMP's symbols (GMP is statically linked)"; fi

# 2. the worker asks for libgmp, found through ../../gmp/lib
if [ "$os" = darwin ]; then
  deps="$(otool -L "$w")"; grep -q "@rpath/$lib " <<<"$deps" || fail "the worker does not load @rpath/$lib:"$'\n'"$deps"
  lc="$(otool -l "$w")"; grep -q "path @executable_path/../../gmp/lib " <<<"$lc" || fail "the worker has no run path @executable_path/../../gmp/lib"
else
  dyn="$(readelf -d "$w")"
  grep -q "NEEDED.*\[$lib\]" <<<"$dyn" || fail "the worker does not need $lib:"$'\n'"$dyn"
  grep -q 'R\(UN\)\?PATH.*\$ORIGIN/../../gmp/lib' <<<"$dyn" || fail "the worker has no run path \$ORIGIN/../../gmp/lib"
fi

# 3. which file the dynamic loader really loads, for a worker at $1.
# GMP_CHECK_LIBRARY_PATH (check.sh's negative test only) is given to the
# loader as DYLD_LIBRARY_PATH / LD_LIBRARY_PATH; macOS drops DYLD_* variables
# on the way through /usr/bin/env, so they cannot be passed directly.
run() { # <worker> [loader-trace variable]
  local v=(); [ -n "${GMP_CHECK_LIBRARY_PATH:-}" ] && v+=("DYLD_LIBRARY_PATH=$GMP_CHECK_LIBRARY_PATH" "LD_LIBRARY_PATH=$GMP_CHECK_LIBRARY_PATH")
  [ -n "${2:-}" ] && v+=("$2")
  echo '{}' | env ${v[@]+"${v[@]}"} "$1"
}
loaded() {
  local out
  if [ "$os" = darwin ]; then
    out="$(run "$1" DYLD_PRINT_LIBRARIES=1 2>&1 >/dev/null)" || true
    sed -n 's/^dyld\[[0-9]*\]: <[^>]*> \(.*libgmp[^ ]*\)$/\1/p; s/^dyld\[[0-9]*\]: \(\/.*libgmp[^ ]*\)$/\1/p' <<<"$out" | head -1
  else
    out="$(run "$1" LD_DEBUG=libs 2>&1 >/dev/null)" || true
    sed -n 's/.*calling init: \(.*libgmp[^ ]*\)$/\1/p' <<<"$out" | head -1
  fi
}
canon() { (cd "$(dirname "$1")" && echo "$(pwd -P)/$(basename "$1")"); }
works() { run "$1" 2>/dev/null | grep -q '"status":"protocol_error"'; }

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/c/.lake/build/bin" "$tmp/c/.lake/gmp/lib"
cp "$w" "$tmp/c/.lake/build/bin/"
tw="$tmp/c/.lake/build/bin/domainc-worker"
works "$w" || fail "the packaged worker does not run"
got="$(loaded "$w")"
[ -n "$got" ] || fail "could not see the worker load libgmp"
[ "$(canon "$got")" = "$(canon "$bundled")" ] || fail "the worker loaded $got, not the bundled $bundled"

# 5. license texts, NOTICE.md, BUILD-INFO (agreeing with gmp-build.sh)
tp="$pkg/third_party/gmp"
for f in NOTICE.md BUILD-INFO COPYING.LESSERv3 COPYINGv3 COPYINGv2; do [ -s "$tp/$f" ] || fail "third_party/gmp/$f is missing"; done
grep -q "GNU LESSER GENERAL PUBLIC LICENSE" "$tp/COPYING.LESSERv3" && grep -q "Version 3" "$tp/COPYING.LESSERv3" || fail "third_party/gmp/COPYING.LESSERv3 is not the LGPL v3"
grep -q "GNU GENERAL PUBLIC LICENSE" "$tp/COPYINGv3" && grep -q "Version 3" "$tp/COPYINGv3" || fail "third_party/gmp/COPYINGv3 is not the GPL v3"
grep -q "GNU GENERAL PUBLIC LICENSE" "$tp/COPYINGv2" && grep -q "Version 2" "$tp/COPYINGv2" || fail "third_party/gmp/COPYINGv2 is not the GPL v2"
cmp -s "$tp/NOTICE.md" "$root/scripts/gmp/NOTICE.md" || fail "third_party/gmp/NOTICE.md differs from scripts/gmp/NOTICE.md"
info() { sed -n "s/^$1=//p" "$tp/BUILD-INFO"; }
want_ver="$(sed -n 's/^version="\(.*\)"$/\1/p' "$root/scripts/gmp-build.sh")"
want_sha="$(sed -n 's/^sha256="\(.*\)"$/\1/p' "$root/scripts/gmp-build.sh")"
[ -n "$want_ver" ] && [ -n "$want_sha" ] || fail "cannot read the version and SHA-256 from scripts/gmp-build.sh"
[ "$(info version)" = "$want_ver" ] || fail "BUILD-INFO says version '$(info version)', gmp-build.sh builds $want_ver"
[ "$(info source-sha256)" = "$want_sha" ] || fail "BUILD-INFO gives the source SHA-256 '$(info source-sha256)', gmp-build.sh pins $want_sha"
[ "$(info source)" = "gmp-$want_ver.tar.xz" ] || fail "BUILD-INFO names the source '$(info source)'"
grep -q "https://gmplib.org/download/gmp/gmp-$want_ver.tar.xz" <<<"$(info source-urls)" || fail "BUILD-INFO gives no source URL on gmplib.org"
[ "$(info license)" = "LGPL-3.0-or-later OR GPL-2.0-or-later" ] || fail "BUILD-INFO gives the license '$(info license)'"
[ "$(info linking)" = dynamic ] && [ "$(info library)" = "$lib" ] && [ "$(info source-modified)" = no ] || fail "BUILD-INFO does not say: $lib, linked dynamically, source not modified"

# 6. the SBOM's GMP entry
LIB="$lib" VER="$want_ver" SRCSHA="$want_sha" LIBSHA="$(shasum -a 256 "$bundled" | cut -d' ' -f1)" node -e '
const s = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8"));
const fail = m => { console.error("gmp-check: SBOM " + m); process.exit(1); };
const e = process.env;
const g = (s.components || []).filter(c => typeof c.name === "string" && c.name.startsWith("GNU MP"));
if (g.length !== 1) fail("has " + g.length + " GMP entries, not 1");
const c = g[0];
if (c.version !== e.VER) fail("gives GMP version " + c.version + ", not " + e.VER);
const lic = (c.licenses || []).map(l => l.expression);
if (lic.length !== 1 || lic[0] !== "LGPL-3.0-or-later OR GPL-2.0-or-later") fail("gives GMP the license " + JSON.stringify(c.licenses));
const prop = n => ((c.properties || []).find(p => p.name === n) || {}).value;
if (prop("domainc:linking") !== "dynamic") fail("does not say GMP is linked dynamically");
if (prop("domainc:bundled-file") !== "compiler/.lake/gmp/lib/" + e.LIB) fail("names the bundled file " + prop("domainc:bundled-file"));
if (prop("domainc:notice") !== "third_party/gmp/NOTICE.md") fail("does not point to third_party/gmp/NOTICE.md");
if (prop("domainc:source-modified") !== "no") fail("does not say the source is not modified");
const h = (c.hashes || []).find(x => x.alg === "SHA-256");
if (!h || h.content !== e.LIBSHA) fail("gives the bundled library the SHA-256 " + (h && h.content) + ", the file has " + e.LIBSHA);
const d = (c.externalReferences || []).find(r => r.type === "distribution");
const dh = d && (d.hashes || []).find(x => x.alg === "SHA-256");
if (!d || d.url !== "https://gmplib.org/download/gmp/gmp-" + e.VER + ".tar.xz" || !dh || dh.content !== e.SRCSHA) fail("does not give the source tarball with its SHA-256 " + e.SRCSHA);
' "$pkg/sbom.cdx.json"
# 7. replacing (last: it changes copies only): without the library the worker does not start; a different
# file in its place is the one loaded
# without the bundled library the worker does not start, or (Linux with
# the system's libgmp.so.10 installed) it loads another libgmp from outside
# the package: either way GMP comes from a separate, replaceable file
if works "$tw"; then
  got="$(loaded "$tw")"
  [ -n "$got" ] || fail "the worker runs without the bundled libgmp and loads no libgmp (is GMP statically linked?)"
  case "$(canon "$got")" in "$(canon "$tmp")"/*) fail "the worker loaded $got from the directory that holds no libgmp" ;; esac
  without="runs with another libgmp ($got)"
else
  without="does not start"
fi
rep="$tmp/c/.lake/gmp/lib/$lib"
cp "$bundled" "$rep"
if [ "$os" = darwin ]; then
  install_name_tool -add_rpath @loader_path/domainc-replaced "$rep" 2>"$tmp/err" || fail "could not make a replacement library: $(cat "$tmp/err")"
  codesign -f -s - "$rep" 2>"$tmp/err" || fail "could not sign the replacement library: $(cat "$tmp/err")"
else
  printf 'replaced by gmp-check\n' > "$tmp/mark"
  objcopy --add-section .domainc_replaced="$tmp/mark" "$rep" 2>"$tmp/err" || fail "could not make a replacement library: $(cat "$tmp/err")"
fi
[ "$(shasum -a 256 < "$rep")" != "$(shasum -a 256 < "$bundled")" ] || fail "could not make a different library to replace with"
works "$tw" || fail "the worker does not run with a replaced libgmp"
got="$(loaded "$tw")"
[ "$(canon "$got")" = "$(canon "$rep")" ] || fail "with libgmp replaced, the worker loaded $got, not $rep"

echo "GMP CHECK OK ($os: linked dynamically, $lib bundled and loaded; without it the worker $without; a replaced $lib is loaded; license texts and source, SBOM)"
