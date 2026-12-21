// Cross-language trace (with ../../goapp and ../../rsapp): per walk, each
// step's draws and outcome, and the final state in the fixtures' wire JSON.
import * as D from "../generated/default/reservation.js";
import { Rng, draw, command, SEED, WALKS, STEPS } from "../src/walk.js";

declare const console: { log(...a: unknown[]): void };

const r = new Rng(SEED);
const walks: unknown[] = [];
for (let walk = 0; walk < WALKS; walk++) {
  let hist: D.Event[] = [];
  const steps: unknown[] = [];
  for (let step = 0; step < STEPS; step++) {
    const d = draw(r);
    const res = D.decide(D.replay(hist), command(d));
    if (res._tag === "Ok") hist = [...hist, ...res.value];
    steps.push([...d, res._tag === "Ok" ? "ok" : res.error]);
  }
  walks.push({ steps, state: D.encodeState(D.replay(hist)) });
}
console.log(JSON.stringify(walks));
