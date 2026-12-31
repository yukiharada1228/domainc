#!/usr/bin/env bash
# ADR-0060: checks scripts/e2e-shards.sh on a list of e2e test names (one per
# line; scripts/e2e-sharded.sh passes the tests it is about to run).
#
# For 2, 3 and 4 processes, on the list as given, with one test added (at
# every place in name order: first, in the middle, last and every place in
# between, such as between two heavy tests) and with each light test removed:
#   - every test is dealt exactly once (the processes together are the list);
#   - the heavy tests are in different processes. Heavy: the tests whose
#     duration in tests/e2e/durations.tsv is at least its `heavy` value.
# Every test in durations.tsv must be in the list (no stale entries). The
# second check needs at least two heavy tests, else it checks nothing: when
# durations.tsv has fewer, every check is also made with durations.tsv where
# the two longest tests of the list are made heavy (their duration raised to
# the `heavy` value), so that it always checks two heavy tests or more.
set -euo pipefail
list="${1:?usage: e2e-shards-test.sh test-names-file}"
root="$(cd "$(dirname "$0")/.." && pwd)"
durations="${E2E_DURATIONS:-$root/tests/e2e/durations.tsv}"
export LC_ALL=C E2E_DURATIONS="$durations"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
fail=0
bad() { echo "e2e-shards-test: $*"; fail=1; }

sort -u "$list" > "$work/base"
[ "$(wc -l < "$work/base")" -eq "$(grep -c . "$list")" ] || bad "the list has a test twice"
awk -F'\t' '$0 !~ /^#/ && NF >= 2 && $1 != "default" && $1 != "heavy" {print $1}' "$durations" | sort > "$work/known"
comm -23 "$work/known" "$work/base" | while read -r t; do echo "e2e-shards-test: durations.tsv lists $t, which is not in the list"; done > "$work/stale"
[ -s "$work/stale" ] && { cat "$work/stale"; fail=1; }
heavy="$(awk -F'\t' '$1 == "heavy" {print $2}' "$durations")"
[ -n "$heavy" ] || { echo "e2e-shards-test: no heavy value in durations.tsv"; exit 1; }
heavies() { awk -F'\t' -v h="$heavy" '$0 !~ /^#/ && NF >= 2 && $1 != "default" && $1 != "heavy" && $2 + 0 >= h + 0 {print $1}' "$1" | sort; }
heavies "$durations" > "$work/heavy"
summary=""
# every check below, on the durations file $1 (named $2 in the messages);
# $3 = need2: it must have two heavy tests or more
check() {
export E2E_DURATIONS="$1"
local durations="$1" on="$2"
heavies "$durations" > "$work/heavy"
[ "$3" != need2 ] || [ "$(wc -l < "$work/heavy")" -ge 2 ] || bad "$on: fewer than two heavy tests (heavy = ${heavy}s)"
rm -f "$work"/v-*

# the variants: as given; one test added, at every place in name order (the
# three named ones: first, middle, last); each light test removed
cp "$work/base" "$work/v-as-given"
count="$(wc -l < "$work/base" | tr -d ' ')"
mid=$(( (count + 1) / 2 ))
i=0
prev=""
while :; do
  # a name between test i and test i+1 (before the first, after the last)
  if [ "$i" -eq 0 ]; then added="Test0Added"; elif [ "$i" -eq "$count" ]; then added="TestZzzzAdded"; else added="${prev}0Added"; fi
  case "$i" in 0) tag=first ;; "$mid") tag=middle ;; "$count") tag=last ;; *) tag="at-$i" ;; esac
  { cat "$work/base"; echo "$added"; } | sort > "$work/v-added-$tag"
  [ "$(grep -nx "$added" "$work/v-added-$tag" | cut -d: -f1)" -eq $(( i + 1 )) ] || bad "$added is not in place $(( i + 1 )) in name order"
  [ "$i" -eq "$count" ] && break
  i=$(( i + 1 )); prev="$(sed -n "${i}p" "$work/base")"
done
for t in $(comm -23 "$work/base" "$work/heavy"); do grep -vx "$t" "$work/base" > "$work/v-removed-$t" || true; done
variants="$(ls "$work"/v-* | wc -l | tr -d ' ')"
for n in 2 3 4; do
  for v in "$work"/v-*; do
    name="${v##*/v-}"
    # dealt in a shuffled order: the result must not depend on the order given
    awk 'BEGIN{srand(7)} {print rand() "\t" $0}' "$v" | sort | cut -f2 > "$work/in"
    "$root/scripts/e2e-shards.sh" "$n" < "$work/in" > "$work/out"
    cut -f2 "$work/out" | sort > "$work/dealt"
    cmp -s "$work/dealt" "$v" || { bad "$on, $n processes, $name: not every test dealt exactly once"; diff "$v" "$work/dealt" || true; }
    awk -F'\t' '$1 < 0 || $1 >= n' n="$n" "$work/out" | grep -q . && bad "$on, $n processes, $name: a process number out of range"
    hs="$({ grep -Fxf "$work/heavy" <(cut -f2 "$work/out") || true; } | wc -l | tr -d ' ')"
    procs="$(awk -F'\t' 'NR == FNR {h[$1]; next} ($2 in h) {print $1}' "$work/heavy" "$work/out" | sort -u | wc -l | tr -d ' ')"
    if [ "$hs" -gt "$n" ]; then
      bad "$on, $n processes, $name: $hs heavy tests cannot be in different processes; time limits 3 x expected, at least 600s"
    elif [ "$procs" -ne "$hs" ]; then
      bad "$on, $n processes, $name: two heavy tests in one process"; cat "$work/out"
    fi
  done
done
# #316: the time limit of a process: 3 times the expected durations added
# up, at least 600 seconds
lim() { "$root/scripts/e2e-shards.sh" --timeout; }
expected() { awk -F'\t' 'NR == FNR { if ($0 ~ /^#/ || NF < 2) next; w[$1] = $2; next } $0 != "" { s += (($0 in w) ? w[$0] : w["default"]) } END { printf "%.2f\n", s }' "$durations" -; }
got="$(printf '' | lim)"; [ "$got" = 600 ] || bad "$on: no tests: limit $got, want 600"
got="$(printf 'NoSuchTestA\n' | lim)"; [ "$got" = 600 ] || bad "$on: one light test: limit $got, want 600"
if [ "$3" = need2 ]; then
  heavy2="$(head -2 "$work/heavy")"
  want="$(printf '%s\n' "$heavy2" | expected | awk '{t = int(3 * $1 + 0.999); if (t < 600) t = 600; print t}')"
  got="$(printf '%s\n' "$heavy2" | lim)"
  [ "$got" = "$want" ] && [ "$got" -gt 600 ] || bad "$on: two heavy tests: limit $got, want $want (above 600)"
fi
for n in 2 3 4; do
  "$root/scripts/e2e-shards.sh" "$n" < "$work/base" > "$work/out"
  for ((s = 0; s < n; s++)); do
    awk -F'\t' -v s="$s" '$1 == s {print $2}' "$work/out" > "$work/p"
    l="$(lim < "$work/p")"; e="$(expected < "$work/p")"
    awk -v l="$l" -v e="$e" 'BEGIN { exit !(l >= 600 && l >= 3 * e) }' || bad "$on, $n processes, process $s: limit ${l}s is below 600s or 3 x ${e}s"
  done
done
summary="$summary; $on: $(wc -l < "$work/heavy" | tr -d ' ') heavy tests ($(paste -sd, "$work/heavy")) in different processes"
}
if [ "$(wc -l < "$work/heavy")" -ge 2 ]; then
  check "$durations" "durations.tsv" need2
else
  # durations.tsv has fewer than two heavy tests: as it is (its heavy tests,
  # if any, in different processes), and with the two longest tests of the
  # list made heavy
  check "$durations" "durations.tsv" any
  awk -F'\t' 'NR == FNR { if ($0 ~ /^#/ || NF < 2) next; w[$1] = $2; next } { print (($0 in w) ? w[$0] : w["default"]) "\t" $0 }' "$durations" "$work/base" |
    sort -t "$(printf '\t')" -k1,1gr -k2,2 | head -2 | cut -f2 > "$work/longest"
  awk -F'\t' -v h="$heavy" 'NR == FNR { l[$1]; next } ($1 in l) && $2 + 0 < h + 0 { $2 = h } { print }' OFS='\t' "$work/longest" "$durations" > "$work/durations-2heavy"
  check "$work/durations-2heavy" "the two longest made heavy ($(paste -sd, "$work/longest"))" need2
fi
[ "$fail" -eq 0 ] || exit 1
echo "ok  e2e dealing: 2, 3 and 4 processes x $variants lists ($count tests as given; one added at each of the $(( count + 1 )) places in name order, first, middle and last among them; each light test removed); every test once$summary; time limits 3 x expected, at least 600s"
