/* ADR-0061: read before every GMP source file on Linux (-include).
   Lean links against an old glibc (2.27). glibc 2.38+ headers redirect
   strtol, sscanf and fscanf to __isoc23_*@GLIBC_2.38 when _GNU_SOURCE is
   defined (GMP's scanf/doscan.c defines it), which that glibc does not
   have; the pre-C23 functions keep libgmp within glibc 2.17. GMP's sources
   are not modified. The only difference is that the C23 versions also read
   0b/0B binary prefixes, which matters only to programs calling GMP's own
   scanf functions (gmp_scanf, ...); the Lean runtime does not call them. */
#define _GNU_SOURCE
#include <features.h>
/* glibc 2.38-2.39: C2X; 2.40+: C23 */
#undef __GLIBC_USE_C2X_STRTOL
#define __GLIBC_USE_C2X_STRTOL 0
#undef __GLIBC_USE_C23_STRTOL
#define __GLIBC_USE_C23_STRTOL 0
