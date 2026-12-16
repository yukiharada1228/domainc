// Checks the Decider laws on a generated module and prints facts as JSON.
// Usage: node decider_harness.mjs <module.js> <StateType> <CommandType> <EventType> <history-json>
import { pathToFileURL } from "node:url";

const [, , path, S, C, V, historyJson] = process.argv;
const mod = await import(pathToFileURL(path).href);
let lawViolations = 0;
let okRows = 0;
for (const s of mod[`all${S}s`]) {
  for (const c of mod[`all${C}s`]) {
    const st = mod.step(s, c);
    const de = mod.decide(s, c);
    if (st._tag !== de._tag) lawViolations++;
    if (st._tag === "Ok" && de._tag === "Ok") {
      okRows++;
      // step(s, c) = fold evolve s (decide(s, c))
      const folded = de.value.reduce((acc, e) => mod.evolve(acc, e), s);
      if (folded !== st.value) lawViolations++;
    }
    if (st._tag === "Error" && de._tag === "Error" && st.error !== de.error) lawViolations++;
  }
}
// replay composition on all pairs of prefixes of the given history
const h = JSON.parse(historyJson);
for (let i = 0; i <= h.length; i++) {
  const prefix = mod.replay(h.slice(0, i));
  const cont = h.slice(i).reduce((acc, e) => mod.evolve(acc, e), prefix);
  if (cont !== mod.replay(h)) lawViolations++;
}
const events = mod[`all${V}s`];
process.stdout.write(JSON.stringify({ lawViolations, okRows, replay: mod.replay(h), events }) + "\n");
