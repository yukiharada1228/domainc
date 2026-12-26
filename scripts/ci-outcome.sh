#!/usr/bin/env bash
# Classify the jobs of a finished CI run, and decide whether to re-run it
# because a runner was never assigned (ADR-0044).
#
#   ci-outcome.sh collect RUN_ID ATTEMPT   jobs of that attempt, as JSON (uses gh api)
#   ci-outcome.sh classify < doc.json      one line per job: id<TAB>name<TAB>outcome
#   ci-outcome.sh decide ATTEMPT MAX < doc.json
#                                          "rerun" or "none:<reason>"
#
# Outcomes:
#   success       the job ran and passed
#   not_acquired  no runner was ever assigned: conclusion cancelled, no runner,
#                 no steps, AND the "not acquired by Runner" annotation.
#                 All four must hold; the capacity notice alone is not enough
#                 (it also appears on jobs whose tests failed).
#   test_failure  the job ran (or failed) and did not pass
#   cancelled     cancelled for another reason (fail-fast, by hand)
#   skipped / other
#
# decide prints "rerun" only when every job that did not pass is
# not_acquired and ATTEMPT < MAX. Any test_failure or other cancellation
# means no re-run, so a test failure is never retried away.
set -euo pipefail

classify_jq='
  .jobs[] |
  ( if .conclusion == "success" then "success"
    elif .conclusion == "cancelled"
         and (.runner_name // "") == ""
         and .step_count == 0
         and any(.annotations[]; test("not acquired by Runner"))
      then "not_acquired"
    elif .conclusion == "cancelled" then "cancelled"
    elif .conclusion == "skipped" then "skipped"
    elif .conclusion == "failure" or .conclusion == "timed_out" then "test_failure"
    else "other" end ) as $o |
  [ (.id|tostring), .name, $o ] | @tsv'

cmd=${1:-}
case "$cmd" in
  collect)
    run=$2 attempt=$3
    jobs=$(gh api "repos/{owner}/{repo}/actions/runs/$run/attempts/$attempt/jobs?per_page=100" \
      --jq '[.jobs[] | {id, name, conclusion, runner_name, step_count: (.steps|length)}]')
    printf '{"jobs":['
    sep=
    for id in $(jq -r '.[].id' <<<"$jobs"); do
      ann=$(gh api "repos/{owner}/{repo}/check-runs/$id/annotations" --jq '[.[].message]')
      printf '%s' "$sep"
      jq -c --argjson id "$id" --argjson ann "$ann" '.[] | select(.id == $id) | . + {annotations: $ann}' <<<"$jobs"
      sep=,
    done
    printf ']}\n'
    ;;
  classify)
    jq -r "$classify_jq"
    ;;
  decide)
    attempt=$2 max=$3
    lines=$(jq -r "$classify_jq")
    if [ -z "$lines" ]; then echo "none:no-jobs"; exit 0; fi
    bad=$(awk -F'\t' '$3 != "success" && $3 != "skipped"' <<<"$lines")
    if [ -z "$bad" ]; then echo "none:passed"; exit 0; fi
    if awk -F'\t' '$3 != "not_acquired" {f=1} END {exit !f}' <<<"$bad"; then
      echo "none:not-only-runner"; exit 0
    fi
    if [ "$attempt" -ge "$max" ]; then echo "none:limit"; exit 0; fi
    echo rerun
    ;;
  *)
    echo "usage: $0 collect RUN ATTEMPT | classify | decide ATTEMPT MAX" >&2
    exit 2
    ;;
esac
