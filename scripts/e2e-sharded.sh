#!/usr/bin/env bash
# #215: run the e2e tests in N processes at once. The tests use t.Chdir and
# t.Setenv, so they cannot run in parallel inside one process; separate
# processes each get their own working directory, environment and (via
# TestMain) their own empty translation-validation cache. The test binary is
# built once. Every test runs exactly once (checked); any failure fails the
# whole run and its shard's output is printed.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
go test -c -tags e2e -o "$work/e2e.test" "$root/tests/e2e"
cd "$root/tests/e2e"
tests=()
while IFS= read -r t; do tests+=("$t"); done < <("$work/e2e.test" -test.list '^Test' | grep '^Test')
[ "${#tests[@]}" -gt 0 ] || { echo "e2e: no tests listed"; exit 1; }
cpus="$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)"
n="${E2E_SHARDS:-$(( cpus < 4 ? cpus : 4 ))}"
[ "$n" -ge 1 ] || n=1
# Tests that modify files shared by every test (in the repository) run alone,
# after all shards have finished. TestStaleBuildRefused edits
# examples/order/Order.lean while it runs (any test using Domain.Order would
# then see a stale build).
exclusive=(TestStaleBuildRefused)
for x in "${exclusive[@]}"; do
  printf '%s\n' "${tests[@]}" | grep -qx "$x" || { echo "e2e: exclusive test $x does not exist"; exit 1; }
done
is_exclusive() { printf '%s\n' "${exclusive[@]}" | grep -qx "$1"; }
# ADR-0060: dealt by measured duration (scripts/e2e-shards.sh, durations in
# tests/e2e/durations.tsv), so the heavy tests are in different processes
# whatever the names of the tests. The dealing is checked first, for 2, 3 and
# 4 processes, on the tests listed here and with one test added.
for x in "${tests[@]}"; do is_exclusive "$x" || echo "$x"; done > "$work/dealt.names"
"$root/scripts/e2e-shards-test.sh" "$work/dealt.names"
for ((s = 0; s < n; s++)); do : > "$work/shard-$s.list"; done
"$root/scripts/e2e-shards.sh" "$n" < "$work/dealt.names" > "$work/dealt"
while IFS="$(printf '\t')" read -r s t; do echo "$t" >> "$work/shard-$s.list"; done < "$work/dealt"
printf '%s\n' "${exclusive[@]}" > "$work/exclusive.list"
# exactly once: the shards together are the listed tests, without repeats
cat "$work"/shard-*.list "$work/exclusive.list" | sort > "$work/assigned"
printf '%s\n' "${tests[@]}" | sort > "$work/listed"
cmp -s "$work/assigned" "$work/listed" || { echo "e2e: shard assignment does not cover every test exactly once"; diff "$work/listed" "$work/assigned"; exit 1; }
start=$(date +%s)
pids=()
for ((s = 0; s < n; s++)); do
  [ -s "$work/shard-$s.list" ] || continue
  re="^($(paste -sd'|' "$work/shard-$s.list"))\$"
  # #316: the limit follows the expected durations of the process's tests
  "$root/scripts/e2e-shards.sh" --timeout < "$work/shard-$s.list" > "$work/shard-$s.limit"
  ( t0=$(date +%s)
    rc=0
    "$work/e2e.test" -test.run "$re" -test.count=1 -test.timeout="$(cat "$work/shard-$s.limit")s" -test.v > "$work/shard-$s.log" 2>&1 || rc=$?
    echo $(( $(date +%s) - t0 )) > "$work/shard-$s.secs"
    exit "$rc" ) &
  pids+=("$s:$!")
done
fail=0
for p in "${pids[@]}"; do
  s="${p%%:*}"
  if ! wait "${p#*:}"; then fail=1; echo "== e2e shard $s FAILED"; cat "$work/shard-$s.log"; fi
done
# then the exclusive tests, alone
if [ "$fail" -eq 0 ]; then
  re="^($(paste -sd'|' "$work/exclusive.list"))\$"
  "$root/scripts/e2e-shards.sh" --timeout < "$work/exclusive.list" > "$work/shard-exclusive.limit"
  t0=$(date +%s)
  if ! "$work/e2e.test" -test.run "$re" -test.count=1 -test.timeout="$(cat "$work/shard-exclusive.limit")s" -test.v > "$work/shard-exclusive.log" 2>&1; then
    fail=1; echo "== e2e exclusive tests FAILED"; cat "$work/shard-exclusive.log"
  fi
  echo $(( $(date +%s) - t0 )) > "$work/shard-exclusive.secs"
fi
# how long each process took, and each test in it (the durations in
# tests/e2e/durations.tsv are taken from these lines of a CI run)
for f in "$work"/shard-*.list "$work/exclusive.list"; do
  b="$(basename "$f" .list)"; [ "$b" = exclusive ] && b=shard-exclusive
  [ -f "$work/$b.secs" ] || continue
  echo "e2e ${b#shard-}: $(cat "$work/$b.secs")s of $(cat "$work/$b.limit")s, $(wc -l < "$f" | tr -d ' ') tests"
  grep -E '^--- (PASS|FAIL): Test' "$work/$b.log" | sed -E 's/^--- (PASS|FAIL): (Test[^ ]*) \(([0-9.]+)s\)$/  \3s\t\2/' | sort -t "$(printf '\t')" -k1,1gr || true
done
# every listed test reported PASS once
ran="$(cat "$work"/shard-*.log | grep -cE '^--- PASS: Test' || true)"
if [ "$fail" -ne 0 ] || [ "$ran" -ne "${#tests[@]}" ]; then
  echo "e2e: FAIL ($ran of ${#tests[@]} tests passed in $n processes)"
  exit 1
fi
echo "ok  e2e: ${#tests[@]} tests in $n processes (then ${#exclusive[@]} alone), $(( $(date +%s) - start ))s"
