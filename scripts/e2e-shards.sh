#!/usr/bin/env bash
# ADR-0060: deal e2e tests to N processes by their measured duration.
#
#   e2e-shards.sh N < test-names     prints "<shard>\t<test>" for every test
#
# The durations are read from tests/e2e/durations.tsv (the only place they
# are kept); a test not listed there counts as the file's `default`. The
# tests are taken longest first (equal durations by name) and each goes to the
# process with the least total so far (equal totals: the lowest number). So
# the k longest tests go to k different processes whenever k <= N, whatever
# the names of the tests and whatever other, shorter tests are added or
# removed. scripts/e2e-shards-test.sh checks this.
#
#   e2e-shards.sh --timeout < test-names   prints the time limit, in seconds,
#                                          of a process running those tests
#
# #316: the limit is 3 times the tests' expected durations added up, and at
# least 600 seconds. A machine that runs every test 1.4 times slower (seen on
# macOS, #311) then stays within it; a test that hangs is still stopped.
set -euo pipefail
durations="${E2E_DURATIONS:-$(cd "$(dirname "$0")/.." && pwd)/tests/e2e/durations.tsv}"
if [ "${1:-}" = --timeout ]; then
  [ -f "$durations" ] || { echo "e2e-shards: $durations not found" >&2; exit 1; }
  awk -F'\t' '
    NR == FNR { if ($0 ~ /^#/ || NF < 2) next; w[$1] = $2; next }
    $0 != "" {
      if (!("default" in w)) { print "e2e-shards: no default in the durations file" > "/dev/stderr"; exit 1 }
      sum += (($0 in w) ? w[$0] : w["default"])
    }
    END { t = int(3 * sum + 0.999); if (t < 600) t = 600; print t }' "$durations" -
  exit 0
fi
n="${1:?usage: e2e-shards.sh N < test-names}"
[ "$n" -ge 1 ] 2>/dev/null || { echo "e2e-shards: N must be a positive number, got '$n'" >&2; exit 1; }
[ -f "$durations" ] || { echo "e2e-shards: $durations not found" >&2; exit 1; }
export LC_ALL=C
awk -F'\t' '
  NR == FNR { if ($0 ~ /^#/ || NF < 2) next; w[$1] = $2; next }
  $0 != "" {
    if (!("default" in w)) { print "e2e-shards: no default in the durations file" > "/dev/stderr"; exit 1 }
    printf "%s\t%s\n", (($0 in w) ? w[$0] : w["default"]), $0
  }' "$durations" - |
  sort -t "$(printf '\t')" -k1,1gr -k2,2 |
  awk -F'\t' -v n="$n" '
    BEGIN { for (s = 0; s < n; s++) load[s] = 0 }
    {
      best = 0
      for (s = 1; s < n; s++) if (load[s] < load[best]) best = s
      load[best] += $1
      printf "%d\t%s\n", best, $2
    }'
