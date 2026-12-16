#!/usr/bin/env bash
# Each tests/negative/*.lean MUST fail to elaborate, and its output MUST contain
# the text given on its "-- EXPECT:" line (so it fails for the intended reason).
set -u
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here/../../compiler"
fail=0
for f in "$here"/*.lean; do
  name="$(basename "$f")"
  expect="$(sed -n 's/^-- EXPECT: //p' "$f" | head -1)"
  if [ -z "$expect" ]; then echo "FAIL (no EXPECT line): $name"; fail=1; continue; fi
  if out="$(lake env lean "$f" 2>&1)"; then
    echo "FAIL (unexpectedly compiled): $name"; fail=1
  elif ! grep -qF -- "$expect" <<<"$out"; then
    echo "FAIL (wrong reason): $name"; echo "$out" | head -5; fail=1
  else
    echo "PASS (rejected as expected): $name"
  fi
done
exit $fail
