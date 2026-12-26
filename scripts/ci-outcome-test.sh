#!/usr/bin/env bash
# Tests for ci-outcome.sh (ADR-0044). The inputs under testdata/ci-outcome
# were recorded from real CI runs with `ci-outcome.sh collect`:
#   not-acquired.json   run 51645038965 attempt 1 (macOS never got a runner)
#   test-failure.json   run 49796962548 attempt 1 (macOS tests failed; the
#                       capacity notice is present on this job too)
#   fail-fast.json      run 49840365453 attempt 1 (Ubuntu failed, macOS
#                       cancelled by fail-fast before any step)
#   success.json        run 51641584608 attempt 1
#   manual-cancel.json  run 50473637406 attempt 1
# Synthetic cases below are derived from those files with jq.
set -euo pipefail
cd "$(dirname "$0")"
D=testdata/ci-outcome
O=./ci-outcome.sh
fail=0

expect() { # name want got
  if [ "$2" = "$3" ]; then echo "ok   $1"; else echo "FAIL $1: want '$2', got '$3'"; fail=1; fi
}
outcome() { # file-or-stdin job-name
  "$O" classify | awk -F'\t' -v n="$1" '$2 == n {print $3}'
}
mac='check (macos-latest)'
ubu='check (ubuntu-latest)'

# classification of recorded runs
expect "not-acquired: macOS"       not_acquired "$(outcome "$mac" < $D/not-acquired.json)"
expect "not-acquired: ubuntu"      success      "$(outcome "$ubu" < $D/not-acquired.json)"
expect "test-failure: macOS"       test_failure "$(outcome "$mac" < $D/test-failure.json)"
expect "fail-fast: macOS"          cancelled    "$(outcome "$mac" < $D/fail-fast.json)"
expect "fail-fast: ubuntu"         test_failure "$(outcome "$ubu" < $D/fail-fast.json)"
expect "manual-cancel: macOS"      cancelled    "$(outcome "$mac" < $D/manual-cancel.json)"
expect "success: macOS"            success      "$(outcome "$mac" < $D/success.json)"

# decisions on recorded runs
expect "decide not-acquired attempt 1"  rerun                 "$("$O" decide 1 3 < $D/not-acquired.json)"
expect "decide not-acquired attempt 2"  rerun                 "$("$O" decide 2 3 < $D/not-acquired.json)"
expect "decide not-acquired at limit"   none:limit            "$("$O" decide 3 3 < $D/not-acquired.json)"
expect "decide test-failure"            none:not-only-runner  "$("$O" decide 1 3 < $D/test-failure.json)"
expect "decide fail-fast"               none:not-only-runner  "$("$O" decide 1 3 < $D/fail-fast.json)"
expect "decide manual-cancel"           none:not-only-runner  "$("$O" decide 1 3 < $D/manual-cancel.json)"
expect "decide success"                 none:passed           "$("$O" decide 1 3 < $D/success.json)"

# synthetic: each of the four conditions is needed
na() { jq --arg n "$mac" "$1" $D/not-acquired.json; }
expect "has steps -> not not_acquired" cancelled \
  "$(na '(.jobs[]|select(.name==$n)|.step_count)=3' | outcome "$mac")"
expect "has runner -> not not_acquired" cancelled \
  "$(na '(.jobs[]|select(.name==$n)|.runner_name)="GitHub Actions 1"' | outcome "$mac")"
expect "capacity notice only -> not not_acquired" cancelled \
  "$(na '(.jobs[]|select(.name==$n)|.annotations)=["Due to capacity constraints, jobs targeting macOS arm64 runners may experience longer queue times."]' | outcome "$mac")"
expect "failure with not-acquired text -> test_failure" test_failure \
  "$(na '(.jobs[]|select(.name==$n)|.conclusion)="failure"' | outcome "$mac")"

# synthetic: a test failure next to a runner problem is never re-run
expect "decide not-acquired + ubuntu failure" none:not-only-runner \
  "$(jq --arg n "$ubu" '(.jobs[]|select(.name==$n)|.conclusion)="failure"' $D/not-acquired.json | "$O" decide 1 3)"
expect "decide both not acquired" rerun \
  "$(jq --arg n "$ubu" '(.jobs[]|select(.name==$n)) |= (.conclusion="cancelled"|.runner_name=""|.step_count=0|.annotations=["The job was not acquired by Runner of type hosted even after multiple attempts"])' $D/not-acquired.json | "$O" decide 1 3)"
# DELIBERATE FAILURE for the negative test of #221 (PR is never merged)
expect "deliberate failure" rerun "$("$O" decide 1 3 < $D/test-failure.json)"
expect "decide no jobs" none:no-jobs "$(echo '{"jobs":[]}' | "$O" decide 1 3)"

if [ $fail -ne 0 ]; then echo "ci-outcome tests FAILED"; exit 1; fi
echo "ci-outcome tests passed"
