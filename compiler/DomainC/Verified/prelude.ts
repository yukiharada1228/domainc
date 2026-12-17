export type Result<T, E> =
  | { readonly _tag: "Ok"; readonly value: T }
  | { readonly _tag: "Error"; readonly error: E };

/** Lean Nat subtraction (saturating); mirrors JOp2.natSub. */
export function natSub(a: bigint, b: bigint): bigint {
  return b <= a ? a - b : 0n;
}

/** Lean Nat division (x / 0 = 0); mirrors JOp2.natDiv. */
export function natDiv(a: bigint, b: bigint): bigint {
  return b === 0n ? 0n : a / b;
}

/** Lean Nat remainder (x % 0 = x); mirrors JOp2.natMod. */
export function natMod(a: bigint, b: bigint): bigint {
  return b === 0n ? a : a % b;
}

export type Desc =
  | { readonly k: "bool" } | { readonly k: "unit" } | { readonly k: "nat" } | { readonly k: "int" }
  | { readonly k: "enum"; readonly cs: ReadonlyArray<string> }
  | { readonly k: "prod"; readonly a: Desc; readonly b: Desc }
  | { readonly k: "sum"; readonly a: Desc; readonly b: Desc }
  | { readonly k: "option"; readonly a: Desc }
  | { readonly k: "result"; readonly e: Desc; readonly a: Desc }
  | { readonly k: "record"; readonly fs: ReadonlyArray<string>; readonly t: Desc }
  | { readonly k: "list"; readonly a: Desc };

const DECIMAL = /^(0|-?[1-9][0-9]*)$/;
function own(j: unknown, k: string): boolean {
  return typeof j === "object" && j !== null && !Array.isArray(j) && Object.prototype.hasOwnProperty.call(j, k);
}
function exact(j: unknown, keys: ReadonlyArray<string>): boolean {
  return typeof j === "object" && j !== null && !Array.isArray(j) &&
    Object.keys(j).length === keys.length && keys.every((k) => own(j, k));
}
function get(j: unknown, k: string): unknown {
  return own(j, k) ? (j as Record<string, unknown>)[k] : undefined;
}
function ok<T>(value: T): Result<T, string> { return { _tag: "Ok", value }; }
function err(error: string): Result<never, string> { return { _tag: "Error", error }; }

/** Records: nested right tuple <-> object with field names. */
function splitN(n: number, v: unknown): unknown[] {
  if (n === 0) return [];
  if (n === 1) return [v];
  const t = v as readonly [unknown, unknown];
  return [t[0], ...splitN(n - 1, t[1])];
}
function joinN(xs: unknown[]): unknown {
  if (xs.length === 0) return null;
  if (xs.length === 1) return xs[0];
  return [xs[0], joinN(xs.slice(1))];
}
function components(n: number, d: Desc): Desc[] {
  if (n === 0) return [];
  if (n === 1) return [d];
  if (d.k !== "prod") throw new Error("record shape");
  return [d.a, ...components(n - 1, d.b)];
}

/** Boundary decoder (NOT verified): JSON value format -> runtime value. */
function decodeV(d: Desc, j: unknown): Result<unknown, string> {
  switch (d.k) {
    case "bool": return typeof j === "boolean" ? ok(j) : err("expected boolean");
    case "unit": return j === null ? ok(null) : err("expected null");
    case "nat": {
      const s = get(j, "$nat");
      if (!exact(j, ["$nat"]) || typeof s !== "string" || !DECIMAL.test(s) || s.startsWith("-")) return err("expected {\"$nat\": non-negative decimal}");
      return ok(BigInt(s));
    }
    case "int": {
      const s = get(j, "$int");
      if (!exact(j, ["$int"]) || typeof s !== "string" || !DECIMAL.test(s)) return err("expected {\"$int\": decimal}");
      return ok(BigInt(s));
    }
    case "enum": return typeof j === "string" && d.cs.includes(j) ? ok(j) : err("bad enum value");
    case "prod": {
      if (!Array.isArray(j) || j.length !== 2) return err("expected pair");
      const a = decodeV(d.a, j[0]); if (a._tag === "Error") return a;
      const b = decodeV(d.b, j[1]); if (b._tag === "Error") return b;
      return ok([a.value, b.value]);
    }
    case "sum": case "option": case "result": {
      const t = get(j, "_tag");
      const one = (tag: string, field: string | null, sub: Desc | null): Result<unknown, string> => {
        if (field === null) return exact(j, ["_tag"]) ? ok({ _tag: tag }) : err("bad tagged value");
        if (!exact(j, ["_tag", field]) || sub === null) return err("bad tagged value");
        const x = decodeV(sub, get(j, field)); if (x._tag === "Error") return x;
        return ok({ _tag: tag, [field]: x.value });
      };
      if (d.k === "sum") return t === "Inl" ? one("Inl", "value", d.a) : t === "Inr" ? one("Inr", "value", d.b) : err("bad sum");
      if (d.k === "option") return t === "None" ? one("None", null, null) : t === "Some" ? one("Some", "value", d.a) : err("bad option");
      return t === "Ok" ? one("Ok", "value", d.a) : t === "Error" ? one("Error", "error", d.e) : err("bad result");
    }
    case "list": {
      if (!Array.isArray(j)) return err("expected array");
      const out: unknown[] = [];
      for (const x of j) { const r = decodeV(d.a, x); if (r._tag === "Error") return r; out.push(r.value); }
      return ok(out);
    }
    case "record": {
      if (!exact(j, d.fs)) return err("bad record");
      const cs = components(d.fs.length, d.t);
      const vals: unknown[] = [];
      for (let i = 0; i < d.fs.length; i++) {
        const x = decodeV(cs[i] as Desc, get(j, d.fs[i] as string)); if (x._tag === "Error") return x;
        vals.push(x.value);
      }
      return ok(joinN(vals));
    }
  }
}

/** Boundary encoder (NOT verified): runtime value -> JSON value format. */
function encodeV(d: Desc, v: unknown): unknown {
  switch (d.k) {
    case "bool": case "unit": case "enum": return v;
    case "nat": return { $nat: (v as bigint).toString() };
    case "int": return { $int: (v as bigint).toString() };
    case "prod": { const t = v as readonly [unknown, unknown]; return [encodeV(d.a, t[0]), encodeV(d.b, t[1])]; }
    case "sum": { const o = v as { _tag: string; value: unknown }; return { _tag: o._tag, value: encodeV(o._tag === "Inl" ? d.a : d.b, o.value) }; }
    case "option": { const o = v as { _tag: string; value?: unknown }; return o._tag === "None" ? { _tag: "None" } : { _tag: "Some", value: encodeV(d.a, o.value) }; }
    case "result": { const o = v as { _tag: string; value?: unknown; error?: unknown }; return o._tag === "Ok" ? { _tag: "Ok", value: encodeV(d.a, o.value) } : { _tag: "Error", error: encodeV(d.e, o.error) }; }
    case "list": return (v as readonly unknown[]).map((x) => encodeV(d.a, x));
    case "record": {
      const cs = components(d.fs.length, d.t);
      const xs = splitN(d.fs.length, v);
      const out: Record<string, unknown> = {};
      d.fs.forEach((f, i) => { out[f] = encodeV(cs[i] as Desc, xs[i]); });
      return out;
    }
  }
}

/** API façade (#84, NOT verified): application value (records as objects)
 * -> runtime value (records as right-nested tuples). */
export function toRep(d: Desc, v: unknown): unknown {
  switch (d.k) {
    case "prod": { const t = v as readonly [unknown, unknown]; return [toRep(d.a, t[0]), toRep(d.b, t[1])]; }
    case "sum": { const o = v as { _tag: string; value: unknown }; return { _tag: o._tag, value: toRep(o._tag === "Inl" ? d.a : d.b, o.value) }; }
    case "option": { const o = v as { _tag: string; value?: unknown }; return o._tag === "None" ? { _tag: "None" } : { _tag: "Some", value: toRep(d.a, o.value) }; }
    case "result": { const o = v as { _tag: string; value?: unknown; error?: unknown }; return o._tag === "Ok" ? { _tag: "Ok", value: toRep(d.a, o.value) } : { _tag: "Error", error: toRep(d.e, o.error) }; }
    case "list": return (v as readonly unknown[]).map((x) => toRep(d.a, x));
    case "record": {
      const cs = components(d.fs.length, d.t);
      const o = v as Record<string, unknown>;
      return joinN(d.fs.map((f, i) => toRep(cs[i] as Desc, o[f])));
    }
    default: return v;
  }
}

/** API façade (#84, NOT verified): runtime value -> application value. */
export function fromRep(d: Desc, v: unknown): unknown {
  switch (d.k) {
    case "prod": { const t = v as readonly [unknown, unknown]; return [fromRep(d.a, t[0]), fromRep(d.b, t[1])]; }
    case "sum": { const o = v as { _tag: string; value: unknown }; return { _tag: o._tag, value: fromRep(o._tag === "Inl" ? d.a : d.b, o.value) }; }
    case "option": { const o = v as { _tag: string; value?: unknown }; return o._tag === "None" ? { _tag: "None" } : { _tag: "Some", value: fromRep(d.a, o.value) }; }
    case "result": { const o = v as { _tag: string; value?: unknown; error?: unknown }; return o._tag === "Ok" ? { _tag: "Ok", value: fromRep(d.a, o.value) } : { _tag: "Error", error: fromRep(d.e, o.error) }; }
    case "list": return (v as readonly unknown[]).map((x) => fromRep(d.a, x));
    case "record": {
      const cs = components(d.fs.length, d.t);
      const xs = splitN(d.fs.length, v);
      const out: Record<string, unknown> = {};
      d.fs.forEach((f, i) => { out[f] = fromRep(cs[i] as Desc, xs[i]); });
      return out;
    }
    default: return v;
  }
}
