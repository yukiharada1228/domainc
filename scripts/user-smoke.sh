#!/usr/bin/env bash
# The fourth dogfooding domain (examples/approval) as a user project: unpack
# the package into a fresh directory, put a symlink to bin/domainc on PATH
# (no --compiler-dir, no DOMAINC_COMPILER_DIR), copy the example and run every
# step. Repository paths are used only for the pinned test tool (tsc) and to
# copy the example in.
set -euo pipefail
archive="$1"
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
tar -xzf "$archive" -C "$tmp"
inst="$(echo "$tmp"/domainc-*)"
unset DOMAINC_COMPILER_DIR DOMAINC_WORKER_NAME
mkdir "$tmp/path" && ln -s "$inst/bin/domainc" "$tmp/path/domainc"
export PATH="$tmp/path:$PATH"
proj="$tmp/approval"
cp -R "$root/examples/approval" "$proj"
rm -rf "$proj/.domainc" "$proj/app/generated" "$proj/app/dist" "$proj/fixtures"
cd "$proj"
domainc doctor >/dev/null
domainc verify >/dev/null
domainc generate --out app/generated/default >/dev/null
domainc generate --backend verified --out app/generated/verified >/dev/null
grep -q '"model": "verified"' app/generated/verified/domainc-manifest.json
grep -q '"ir": "verified"' app/generated/verified/domainc-manifest.json || { echo "approval: ir not verified"; cat app/generated/verified/domainc-manifest.json; exit 1; }
grep -q '"backend": "verified"' app/generated/verified/domainc-manifest.json
grep -q '"emission": "not_verified"' app/generated/verified/domainc-manifest.json
domainc generate --target go --out gogen >/dev/null
domainc generate --target rust --out rsgen >/dev/null
printf 'module approval\n\ngo 1.26\n' > gogen/go.mod
(cd gogen && go vet ./...)
if command -v rustc >/dev/null; then
  rustc --edition 2021 --crate-type lib -D warnings rsgen/approval.rs -o "$tmp/libapproval.rlib"
fi
domainc testgen --out fixtures >/dev/null
# every command has accepted and rejected decide fixtures (#148)
node -e '
const cases = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8")).cases.filter((c) => c.fn === "Approval_decide");
const seen = new Set();
for (const c of cases) {
  let v = c.arg[1], k = 0;
  while (k < 5 && v._tag === "Inr") { v = v.value; k++; }
  seen.add(k + "/" + c.expected._tag);
}
if (seen.size !== 12) { console.error("decide fixtures per (command, outcome):", [...seen].sort()); process.exit(1); }
' fixtures/approval.fixtures.json
graph="$(domainc graph --abstract 2>/dev/null)"
for e in "idle --> reviewing : submit" "reviewing --> returned : sendBack" "returned --> reviewing : resubmit" "reviewing --> settled : finalize"; do
  echo "$graph" | grep -qF "$e" || { echo "abstract graph lacks '$e'"; echo "$graph"; exit 1; }
done
"$root/tests/ts/node_modules/.bin/tsc" -p app/tsconfig.json
out="$(node app/dist/test/app.test.js)"
echo "$out" | grep -q '"failures":\[\]' || { echo "approval app tests: $out"; exit 1; }
# Go app (standard library only) and Rust app (rustc, std only) on the façade
domainc generate --target go --out goapp/approval >/dev/null
domainc generate --target rust --out rsapp/gen >/dev/null
[ -z "$(cd goapp && gofmt -l .)" ] || { echo "goapp: not gofmt-clean"; (cd goapp && gofmt -l .); exit 1; }
(cd goapp && go vet ./... && go test -count=1 ./... >/dev/null)
(cd rsapp && rustc --edition 2021 -D warnings -o app main.rs && ./app >/dev/null)
# the same walks in TS, Go and Rust: identical decisions and final states
node app/dist/test/trace.js > "$tmp/trace-ts.json"
(cd goapp && go run ./cmd/trace) > "$tmp/trace-go.json"
(cd rsapp && ./app trace) > "$tmp/trace-rs.json"
node -e '
const fs = require("fs");
const canon = (v) => Array.isArray(v) ? v.map(canon) : v && typeof v === "object" ? Object.fromEntries(Object.keys(v).sort().map((k) => [k, canon(v[k])])) : v;
const [ts, go, rs] = process.argv.slice(1).map((f) => JSON.stringify(canon(JSON.parse(fs.readFileSync(f, "utf8")))));
const walks = JSON.parse(ts);
if (walks.length !== 200 || walks.some((w) => w.steps.length !== 40)) { console.error("trace shape"); process.exit(1); }
if (ts !== go || ts !== rs) { console.error("TS / Go / Rust traces differ:", ts === go ? "" : "go", ts === rs ? "" : "rust"); process.exit(1); }
' "$tmp/trace-ts.json" "$tmp/trace-go.json" "$tmp/trace-rs.json"
echo "USER SMOKE OK (approval from $(basename "$archive"): TS $out; Go and Rust apps; TS = Go = Rust on 200 walks)"
