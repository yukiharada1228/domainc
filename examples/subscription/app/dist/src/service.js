// Application service: load history, replay, decide, append.
// The domain logic (decide/evolve/replay/netRevenue) is the generated code.
import { EventStore } from "./store.js";
export class SubscriptionService {
    domain;
    store;
    constructor(domain, store = new EventStore()) {
        this.domain = domain;
        this.store = store;
    }
    handle(id, command) {
        const { events, version } = this.store.load(id);
        const decision = this.domain.decide(this.domain.replay(events), command);
        if (decision._tag === "Error")
            return { ok: false, error: decision.error };
        const newVersion = this.store.append(id, version, decision.value);
        return { ok: true, state: this.domain.replay([...events, ...decision.value]), events: decision.value, version: newVersion };
    }
    state(id) {
        return this.domain.replay(this.store.load(id).events);
    }
    netRevenue(id) {
        return this.domain.netRevenue(this.store.load(id).events);
    }
}
