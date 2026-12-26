#!/usr/bin/env bash
# Runs every check required by the plan's Definition of Done (§16) for P0/P1.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
# #211: every run starts with its own empty translation-validation cache
# (never the user's cache, never a previous run's entries)
DOMAINC_CACHE_DIR="$(mktemp -d)/tv"
export DOMAINC_CACHE_DIR

echo "== go vet / go test (unit, fake worker)"
test -z "$(gofmt -l cmd internal tests)" || { echo "gofmt needed:"; gofmt -l cmd internal tests; exit 1; }
go vet ./...
go vet -tags e2e ./tests/e2e
go test ./...

echo "== lean build (worker, audit self-test, compile-time tests)"
(cd compiler && lake build domainc-worker domainc-worker-test audit-selftest irts-selftest tv-selftest Tests.Backend Tests.IR Tests.Lower Tests.AccountSpec Tests.Explore Tests.Derive Tests.Fixtures.ProofRecipe)

echo "== module boundaries (IR must not depend on frontend/backend/CLI protocol)"
if grep -hE '^import ' compiler/DomainC/IR/*.lean | grep -vE '^import (DomainC\.IR\.|Lean\.Data\.Json$)'; then
  echo "IR imports a forbidden module"; exit 1
fi

echo "== proof audit self-test"
compiler/.lake/build/bin/audit-selftest

echo "== translation validation self-test (genuine lowering accepted, wrong lowering rejected)"
# one process per check (#130): memory is not reclaimed between environments
tv_checks="$(compiler/.lake/build/bin/tv-selftest --list)"
test -n "$tv_checks" || { echo "tv-selftest --list returned nothing"; exit 1; }
for c in $tv_checks; do
  compiler/.lake/build/bin/tv-selftest "$c" || { echo "translation validation self-test '$c' failed"; exit 1; }
done

echo "== no sorry/admit/native_decide in trusted sources"
if grep -rnE '\b(sorry|admit|native_decide)\b' --include='*.lean' compiler/DomainC compiler/Main.lean compiler/Registry.lean examples \
    | grep -vE '^\S+:[0-9]+:\s*(--|/-|\*)' | grep -v '`sorry`\|`admit`\|`native_decide`\|sorryAx\|(sorry/admit)\|(from `sorry`'; then
  echo "found forbidden tactic in trusted sources"; exit 1
fi

echo "== domainc check (audit of registered entry)"
go build -o bin/domainc ./cmd/domainc
DOMAINC_COMPILER_DIR="$root/compiler" bin/domainc check --entry Domain.Order

echo "== negative Lean tests (must fail for the intended reason)"
tests/negative/run.sh

echo "== e2e (tsc strict, differential, golden, regeneration)"
(cd tests/ts && npm ci --no-audit --no-fund >/dev/null)
scripts/e2e-sharded.sh

echo "== README quickstart (clean demo dir)"
scripts/readme-smoke.sh | tail -1

echo "== CI job classification (runner not acquired vs test failure)"
scripts/ci-outcome-test.sh | tail -1

echo "== licenses"
scripts/license-check.sh

echo "== package + install smoke (relocated install, no repo paths)"
archive="$(scripts/package.sh | tail -1)"
scripts/install-smoke.sh "$archive" | tail -1

echo "== user projects from the package (examples/approval, examples/reservation)"
# METRICS: timings, testgen cases and generated lines of both domains (#176)
smoke_out="$(scripts/user-smoke.sh "$archive")" || { echo "$smoke_out" | tail -20; echo "user smoke failed"; exit 1; }
echo "$smoke_out" | grep -E '^(METRICS|USER SMOKE OK)'


echo "ALL CHECKS PASSED"
