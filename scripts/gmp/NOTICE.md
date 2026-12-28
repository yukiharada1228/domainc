# GNU MP (GMP) in this package

`compiler/.lake/build/bin/domainc-worker` uses the GNU Multiple Precision
Arithmetic Library (GMP), through the Lean runtime. GMP is **not** part of
domainc and is not under domainc's license (Apache-2.0).

- License: GNU LGPL v3 or later, or GNU GPL v2 or later, at your choice
  (`LGPL-3.0-or-later OR GPL-2.0-or-later`). This package distributes GMP
  under the LGPL v3. The texts are in this directory: `COPYING.LESSERv3`
  (LGPL v3), `COPYINGv3` (GPL v3, which the LGPL v3 refers to) and
  `COPYINGv2` (GPL v2).
- Linking: **dynamic**. The library is the separate file in
  `compiler/.lake/gmp/lib/` (`libgmp.so.10` on Linux, `libgmp.10.dylib` on
  macOS). It is not modified: it is built from the unmodified official
  source release.
- Exact version, source checksum and build settings: `BUILD-INFO` in this
  directory.

## Source code
The complete source of the GMP release used here is the official tarball
named in `BUILD-INFO`, available from <https://gmplib.org/download/gmp/> and
<https://ftp.gnu.org/gnu/gmp/>; check it against the SHA-256 in
`BUILD-INFO`. domainc's script that builds it from that tarball is
`scripts/gmp-build.sh` (with `scripts/gmp/glibc-compat.h` on Linux) in the
domainc source repository.

## Replacing GMP
You may replace the bundled library with another build of GMP (a compatible
version with the same soname, `libgmp.so.10` / `libgmp.10.dylib`): put your
file in place of the one in `compiler/.lake/gmp/lib/`. The worker loads the
library from that directory (run path `$ORIGIN/../../gmp/lib` on Linux,
`@executable_path/../../gmp/lib` on macOS). On macOS, set the install name of
your build to `@rpath/libgmp.10.dylib`
(`install_name_tool -id @rpath/libgmp.10.dylib <file>`). On Linux, your build
must not require a newer glibc than your system has.
