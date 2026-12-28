/* ADR-0061: read before every GMP source file on Linux (-include).
   Lean links against an old glibc (2.27). glibc 2.38+ headers redirect
   strtol to __isoc23_strtol@GLIBC_2.38 when _GNU_SOURCE is defined (GMP's
   scanf/doscan.c defines it), which that glibc does not have. Keeping the
   pre-C23 strtol keeps libgmp within the old glibc. GMP's sources are not
   modified; only base-10 exponents are parsed with strtol, where the two
   behave the same. */
#define _GNU_SOURCE
#include <features.h>
#undef __GLIBC_USE_C2X_STRTOL
#define __GLIBC_USE_C2X_STRTOL 0
