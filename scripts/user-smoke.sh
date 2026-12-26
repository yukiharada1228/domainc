#!/usr/bin/env bash
# The fourth dogfooding domain (examples/approval) as a user project: unpack
# the package into a fresh directory, put a symlink to bin/domainc on PATH
# (no --compiler-dir, no DOMAINC_COMPILER_DIR), copy the example and run every
# step. Repository paths are used only for the pinned test tool (tsc); the
# examples come from the package (#246).
set -euo pipefail
archive="$1"
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
tar -xzf "$archive" -C "$tmp"
inst="$(echo "$tmp"/domainc-*)"
unset DOMAINC_COMPILER_DIR DOMAINC_WORKER_NAME
# #212: its own empty translation-validation cache (never the user's)
export DOMAINC_CACHE_DIR="$tmp/tvcache"
mkdir "$tmp/path" && ln -s "$inst/bin/domainc" "$tmp/path/domainc"
export PATH="$tmp/path:$PATH"
# seconds (one decimal) a command takes; metrics are printed at the end
now() { node -e 'console.log(Date.now())'; }
timed() { local s e; s=$(now); "$@" >/dev/null; e=$(now); echo $(( (e - s) / 100 )) | sed 's/\(.\)$/.\1/; s/^\./0./'; }
# verified breakdown from --timings-json (#187): worker total, translation
# validation in total, and the three slowest definitions; a missing or
# malformed file fails the smoke
breakdown() {
  node -e '
const t = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8")).timings;
const ms = (n) => { const x = t.find((e) => e.name === n); if (!x) { console.error("timings lack " + n); process.exit(1); } return x.ms; };
// #231: per-definition timings overlap; the whole is "total (elapsed)"
const tv = t.filter((e) => e.name.startsWith("translation validation: ") && e.name !== "translation validation: total (elapsed)");
if (tv.length < 3) { console.error("too few translation validation timings"); process.exit(1); }
if (t.some((e) => e.name.includes("re-check"))) { console.error("a cache miss with a re-check of cached proofs"); process.exit(1); }
const per = new Map();
// #231: the tv and e2e chunks of a definition overlap: take the longer, not the sum
for (const e of tv) { const m = /^translation validation: (?:tv|e2e) (.*)$/.exec(e.name); if (m) per.set(m[1], Math.max(per.get(m[1]) || 0, e.ms)); }
const top = [...per].sort((a, b) => b[1] - a[1]).slice(0, 3).map(([n, v]) => n.split(".").pop() + " " + (v / 1000).toFixed(1) + "s").join(", ");
const s = (v) => (v / 1000).toFixed(1) + "s";
console.log("worker " + s(ms("total (worker)")) + ", translation validation " + s(ms("translation validation: total (elapsed)")) + " (slowest: " + top + ")");
' "$1"
}
# 1-minute load average (#227), printed next to each verified timing so a
# slow run can be told apart from a slow machine
load1() { if [ -r /proc/loadavg ]; then cut -d' ' -f1 /proc/loadavg; else sysctl -n vm.loadavg | awk '{print $2}'; fi; }
# warm run (#212): the same verified generation again must reuse the cached
# translation validation and publish byte-identical files. #227: its
# --timings-json must show the re-check (statements, kernel check, audit) and
# no proof search, or the smoke fails. Prints "<s>s (cache hit, identical
# output) [re-check ...; project build ...; load ...]"
warm() {
  local name="$1" cold="$2" warm_out="$3" s e l brk
  l=$(load1)
  s=$(now)
  domainc generate --backend verified --out "$warm_out" --timings-json "$tmp/$name-warm.json" >/dev/null 2>"$tmp/$name-warm.err" || { cat "$tmp/$name-warm.err"; exit 1; }
  e=$(now)
  grep -q "translation validation: reused from cache" "$tmp/$name-warm.err" || { echo "$name: the warm run did not hit the cache"; cat "$tmp/$name-warm.err"; exit 1; }
  diff -r "$cold" "$warm_out" >/dev/null || { echo "$name: the cached run published different files"; diff -r "$cold" "$warm_out"; exit 1; }
  rm -rf "$warm_out"
  brk=$(node -e '
const t = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8")).timings;
const ms = (n) => { const x = t.find((e) => e.name === n); return x ? x.ms : null; };
const p = "translation validation: re-check: ";
const need = ["translation validation: cached proofs re-checked (statements, kernel, audit)", p + "statements (elaborated now, alongside the kernel check)", p + "kernel check of the cached proofs", p + "audit", "total (worker)", "cli total (project build, worker)"];
const miss = need.filter((n) => ms(n) === null);
const searched = t.filter((e) => /^translation validation: (tv|e2e) /.test(e.name)).length;
if (miss.length || searched) { console.error("reported a cache hit, but the timings lack " + JSON.stringify(miss) + " or show " + searched + " proof searches"); process.exit(1); }
const s = (v) => (v / 1000).toFixed(1) + "s";
console.log("re-check " + s(ms(need[0])) + ": statements " + s(ms(need[1])) + ", kernel " + s(ms(need[2])) + ", audit " + s(ms(need[3])) + "; project build " + s(ms(need[5]) - ms(need[4])));
' "$tmp/$name-warm.json") || { echo "$name: cache report and work disagree"; exit 1; }
  echo "$(echo $(( (e - s) / 100 )) | sed 's/\(.\)$/.\1/; s/^\./0./')s (cache hit, identical output) [$brk; load $l]"
}
# the cold run must have validated (cache miss)
cold_miss() {
  grep -q "translation validation: validated (cache miss" "$1" || { echo "the cold run did not validate"; cat "$1"; exit 1; }
}
# non-blank lines of a theorem's statement and proof, up to the next
# top-level declaration (#202: size of the step proofs)
thm_lines() {
  awk -v t="theorem $2 " 'index($0, t) == 1 { f = 1; n = 0 } f && /^(theorem|def|structure|abbrev|inductive|end|\/-)/ && index($0, t) != 1 { f = 0 } f && NF { n++ } END { print n + 0 }' "$1"
}
proj="$tmp/approval"
# #246: the example as packaged (what a user unpacks), not the repository copy
cp -R "$inst/examples/approval" "$proj"
rm -rf "$proj/.domainc" "$proj/app/generated" "$proj/app/dist" "$proj/fixtures"
cd "$proj"
domainc doctor >/dev/null
a_check=$(timed domainc check)
domainc verify >/dev/null
domainc generate --out app/generated/default >/dev/null
a_lc=$(load1)
a_ver=$(timed domainc generate --backend verified --out app/generated/verified --timings-json "$tmp/a-timings.json" 2>"$tmp/a-cold.err")
cold_miss "$tmp/a-cold.err"
a_brk=$(breakdown "$tmp/a-timings.json")
a_warm=$(warm approval app/generated/verified app/generated/verified-warm)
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
a_cases=$(node -e 'console.log(JSON.parse(require("fs").readFileSync(process.argv[1],"utf8")).cases.length)' fixtures/approval.fixtures.json)
a_step="step_preserves $(thm_lines spec/Approval.lean step_preserves)"
a_lines="ts=$(wc -l < app/generated/default/approval.ts | tr -d ' ') go=$(wc -l < gogen/approval.go | tr -d ' ') rust=$(wc -l < rsgen/approval.rs | tr -d ' ')"
approval_out="$out"

# The fifth dogfooding domain (examples/reservation, #172): a larger domain
# (5 booking states, 8 commands, 12 errors) through the same steps
proj="$tmp/reservation"
# #246: the example as packaged (what a user unpacks), not the repository copy
cp -R "$inst/examples/reservation" "$proj"
rm -rf "$proj/.domainc" "$proj/app/generated" "$proj/app/dist" "$proj/fixtures"
cd "$proj"
r_check=$(timed domainc check)
# domainc verify: median of 5 runs; proof size of the spec (#191)
r_vs=$(for _ in 1 2 3 4 5; do timed domainc verify; done | sort -n | sed -n 3p)
r_spec="$(wc -l < spec/Reservation.lean | tr -d ' ') lines, $(grep -c '^theorem ' spec/Reservation.lean) theorems"
r_step="step_preserves $(thm_lines spec/Reservation.lean step_preserves), step_full $(thm_lines spec/Reservation.lean step_full)"
r_def=$(timed domainc generate --out app/generated/default)
r_lc=$(load1)
r_ver=$(timed domainc generate --backend verified --out app/generated/verified --timings-json "$tmp/r-timings.json" 2>"$tmp/r-cold.err")
cold_miss "$tmp/r-cold.err"
r_brk=$(breakdown "$tmp/r-timings.json")
r_warm=$(warm reservation app/generated/verified app/generated/verified-warm)
grep -q '"ir": "verified"' app/generated/verified/domainc-manifest.json || { echo "reservation: ir not verified"; cat app/generated/verified/domainc-manifest.json; exit 1; }
grep -q '"emission": "not_verified"' app/generated/verified/domainc-manifest.json
r_go=$(timed domainc generate --target go --out goapp/reservation)
r_rs=$(timed domainc generate --target rust --out rsapp/gen)
r_tg=$(timed domainc testgen --out fixtures)
# every command has accepted decide fixtures and every error kind occurs (#174)
node -e '
const cases = JSON.parse(require("fs").readFileSync(process.argv[1], "utf8")).cases.filter((c) => c.fn === "Reservation_decide");
const ok = new Set(), errs = new Set();
for (const c of cases) {
  let v = c.arg[1], k = 0;
  while (k < 7 && v._tag === "Inr") { v = v.value; k++; }
  if (c.expected._tag === "Ok") ok.add(k); else errs.add(c.expected.error);
}
if (ok.size !== 8 || errs.size !== 12) { console.error("reservation decide fixtures: accepted commands", [...ok].sort(), "errors", [...errs].sort()); process.exit(1); }
' fixtures/reservation.fixtures.json
graph="$(domainc graph --abstract 2>/dev/null)"
for e in "idle --> open : addItem" "open --> holding : hold" "holding --> committed : confirm" "committed --> open : fulfill" "holding --> open : expire"; do
  echo "$graph" | grep -qF "$e" || { echo "reservation abstract graph lacks '$e'"; echo "$graph"; exit 1; }
done
"$root/tests/ts/node_modules/.bin/tsc" -p app/tsconfig.json
out="$(RESERVATION_FIXTURES=fixtures/reservation.fixtures.json node app/dist/test/app.test.js)"
echo "$out" | grep -q '"failures":\[\]' || { echo "reservation app tests: $out"; exit 1; }
[ -z "$(cd goapp && gofmt -l .)" ] || { echo "reservation goapp: not gofmt-clean"; (cd goapp && gofmt -l .); exit 1; }
(cd goapp && go vet ./... && go test -count=1 ./... >/dev/null)
(cd rsapp && rustc --edition 2021 -D warnings -o app main.rs && ./app >/dev/null)
node app/dist/test/trace.js > "$tmp/rtrace-ts.json"
(cd goapp && go run ./cmd/trace) > "$tmp/rtrace-go.json"
(cd rsapp && ./app trace) > "$tmp/rtrace-rs.json"
node -e '
const fs = require("fs");
const canon = (v) => Array.isArray(v) ? v.map(canon) : v && typeof v === "object" ? Object.fromEntries(Object.keys(v).sort().map((k) => [k, canon(v[k])])) : v;
const [ts, go, rs] = process.argv.slice(1).map((f) => JSON.stringify(canon(JSON.parse(fs.readFileSync(f, "utf8")))));
const walks = JSON.parse(ts);
if (walks.length !== 200 || walks.some((w) => w.steps.length !== 60)) { console.error("reservation trace shape"); process.exit(1); }
if (ts !== go || ts !== rs) { console.error("reservation TS / Go / Rust traces differ:", ts === go ? "" : "go", ts === rs ? "" : "rust"); process.exit(1); }
' "$tmp/rtrace-ts.json" "$tmp/rtrace-go.json" "$tmp/rtrace-rs.json"
r_cases=$(node -e 'console.log(JSON.parse(require("fs").readFileSync(process.argv[1],"utf8")).cases.length)' fixtures/reservation.fixtures.json)
r_lines="ts=$(wc -l < app/generated/default/reservation.ts | tr -d ' ') go=$(wc -l < goapp/reservation/reservation.go | tr -d ' ') rust=$(wc -l < rsapp/gen/reservation.rs | tr -d ' ')"
echo "METRICS approval: check ${a_check}s, step proof lines [${a_step}], generate --backend verified cold ${a_ver}s [${a_brk}; load ${a_lc}] / warm ${a_warm}, testgen cases ${a_cases}, generated lines ${a_lines}"
echo "METRICS reservation: check ${r_check}s, verify ${r_vs}s (median of 5), spec ${r_spec}, step proof lines [${r_step}], generate ts ${r_def}s / verified cold ${r_ver}s [${r_brk}; load ${r_lc}] / warm ${r_warm} / go ${r_go}s / rust ${r_rs}s, testgen ${r_tg}s, testgen cases ${r_cases}, generated lines ${r_lines}"
echo "USER SMOKE OK (approval from $(basename "$archive"): TS $approval_out; Go and Rust apps; TS = Go = Rust on 200 walks)"
echo "$out" | head -1
echo "USER SMOKE OK (reservation: TS $(echo "$out" | tail -1); Go and Rust apps; TS = Go = Rust on 200 x 60 walks; ir=verified; all commands and errors in fixtures)"
