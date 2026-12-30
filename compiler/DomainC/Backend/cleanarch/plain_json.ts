// Plain JSON for the outside of the application: requests the controller
// accepts and view models the presenter returns. Nat and Int are decimal
// strings on output (a JSON number is also accepted on input when it is a
// safe integer); enums are strings; records are objects; a variant is an
// object with its constructor under the tag field; an option is null or the
// value ({"some": value} when the value could itself be null).
// This is not the storage format of events: use the domain module's
// encode / decode functions (the fixtures' value format) for that.

export type JsonValue = null | boolean | number | string | ReadonlyArray<JsonValue> | { readonly [key: string]: JsonValue };

export type PlainDesc =
  | { readonly k: "nat" | "int" | "bool" | "unit" }
  | { readonly k: "enum"; readonly cs: ReadonlyArray<string> }
  | { readonly k: "prod" | "sum"; readonly a: PlainDesc; readonly b: PlainDesc }
  | { readonly k: "option"; readonly a: PlainDesc; readonly tagged: boolean }
  | { readonly k: "list"; readonly a: PlainDesc }
  | { readonly k: "result"; readonly e: PlainDesc; readonly a: PlainDesc }
  | RecordDesc
  | { readonly k: "var"; readonly tag: string; readonly cs: ReadonlyArray<string>; readonly alts: ReadonlyArray<RecordDesc> };

export interface RecordDesc {
  readonly k: "rec";
  readonly fs: ReadonlyArray<string>;
  readonly cs: ReadonlyArray<PlainDesc>;
}

export type Parsed<T> = { readonly ok: true; readonly value: T } | { readonly ok: false; readonly message: string };

const DECIMAL = /^(0|-?[1-9][0-9]*)$/;

function isObject(j: unknown): j is Record<string, unknown> {
  return typeof j === "object" && j !== null && !Array.isArray(j);
}

function has(o: Record<string, unknown>, k: string): boolean {
  return Object.prototype.hasOwnProperty.call(o, k);
}

function fail(path: string, what: string): { readonly ok: false; readonly message: string } {
  return { ok: false, message: `${path === "" ? "request" : path}: ${what}` };
}

function done<T>(value: T): Parsed<T> {
  return { ok: true, value };
}

function sub(path: string, field: string): string {
  return path === "" ? field : `${path}.${field}`;
}

/** The first problem with the keys of `o` (missing before unknown), if any. */
function keyProblem(o: Record<string, unknown>, keys: ReadonlyArray<string>): string | undefined {
  for (const k of keys) if (!has(o, k)) return `missing field "${k}"`;
  const extra = Object.keys(o).filter((k) => !keys.includes(k)).sort();
  return extra.length === 0 ? undefined : `unknown field "${extra[0]}"`;
}

function fields(d: RecordDesc, o: Record<string, unknown>, path: string, into: Record<string, unknown>): Parsed<Record<string, unknown>> {
  for (let i = 0; i < d.fs.length; i++) {
    const f = d.fs[i] as string;
    const r = fromPlain(d.cs[i] as PlainDesc, o[f], sub(path, f));
    if (!r.ok) return r;
    into[f] = r.value;
  }
  return done(into);
}

/** Plain JSON -> a value of the domain module's types; the message names the offending field. */
export function fromPlain(d: PlainDesc, j: unknown, path: string = ""): Parsed<unknown> {
  switch (d.k) {
    case "nat":
    case "int": {
      const what = d.k === "nat" ? "expected a natural number (decimal string or integer)" : "expected an integer (decimal string or integer)";
      let n: bigint;
      if (typeof j === "string" && DECIMAL.test(j)) n = BigInt(j);
      else if (typeof j === "number" && Number.isSafeInteger(j)) n = BigInt(j);
      else return fail(path, what);
      return d.k === "nat" && n < 0n ? fail(path, what) : done(n);
    }
    case "bool":
      return typeof j === "boolean" ? done(j) : fail(path, "expected true or false");
    case "unit":
      return j === null ? done(null) : fail(path, "expected null");
    case "enum":
      return typeof j === "string" && d.cs.includes(j) ? done(j) : fail(path, `expected one of ${d.cs.join(", ")}`);
    case "prod": {
      if (!Array.isArray(j) || j.length !== 2) return fail(path, "expected an array of 2 elements");
      const a = fromPlain(d.a, j[0], `${path}[0]`);
      if (!a.ok) return a;
      const b = fromPlain(d.b, j[1], `${path}[1]`);
      if (!b.ok) return b;
      return done([a.value, b.value]);
    }
    case "sum": {
      if (isObject(j) && Object.keys(j).length === 1 && has(j, "inl")) {
        const r = fromPlain(d.a, j["inl"], sub(path, "inl"));
        return r.ok ? done({ _tag: "Inl", value: r.value }) : r;
      }
      if (isObject(j) && Object.keys(j).length === 1 && has(j, "inr")) {
        const r = fromPlain(d.b, j["inr"], sub(path, "inr"));
        return r.ok ? done({ _tag: "Inr", value: r.value }) : r;
      }
      return fail(path, 'expected {"inl": value} or {"inr": value}');
    }
    case "option": {
      if (j === null) return done({ _tag: "None" });
      if (!d.tagged) {
        const r = fromPlain(d.a, j, path);
        return r.ok ? done({ _tag: "Some", value: r.value }) : r;
      }
      if (isObject(j) && Object.keys(j).length === 1 && has(j, "some")) {
        const r = fromPlain(d.a, j["some"], sub(path, "some"));
        return r.ok ? done({ _tag: "Some", value: r.value }) : r;
      }
      return fail(path, 'expected null or {"some": value}');
    }
    case "result": {
      if (isObject(j) && Object.keys(j).length === 1 && has(j, "ok")) {
        const r = fromPlain(d.a, j["ok"], sub(path, "ok"));
        return r.ok ? done({ _tag: "Ok", value: r.value }) : r;
      }
      if (isObject(j) && Object.keys(j).length === 1 && has(j, "error")) {
        const r = fromPlain(d.e, j["error"], sub(path, "error"));
        return r.ok ? done({ _tag: "Error", error: r.value }) : r;
      }
      return fail(path, 'expected {"ok": value} or {"error": value}');
    }
    case "list": {
      if (!Array.isArray(j)) return fail(path, "expected an array");
      const out: unknown[] = [];
      for (let i = 0; i < j.length; i++) {
        const r = fromPlain(d.a, j[i], `${path}[${i}]`);
        if (!r.ok) return r;
        out.push(r.value);
      }
      return done(out);
    }
    case "rec": {
      if (!isObject(j)) return fail(path, "expected an object");
      const problem = keyProblem(j, d.fs);
      return problem === undefined ? fields(d, j, path, {}) : fail(path, problem);
    }
    case "var": {
      if (!isObject(j)) return fail(path, "expected an object");
      const tag = j[d.tag];
      const i = has(j, d.tag) && typeof tag === "string" ? d.cs.indexOf(tag) : -1;
      if (i < 0) return fail(sub(path, d.tag), `expected one of ${d.cs.join(", ")}`);
      const alt = d.alts[i] as RecordDesc;
      const problem = keyProblem(j, [d.tag, ...alt.fs]);
      return problem === undefined ? fields(alt, j, path, { [d.tag]: d.cs[i] }) : fail(path, problem);
    }
  }
}

/** A value of the domain module's types -> plain JSON. */
export function toPlain(d: PlainDesc, v: unknown): JsonValue {
  switch (d.k) {
    case "nat":
    case "int":
      return (v as bigint).toString();
    case "bool":
      return v as boolean;
    case "unit":
      return null;
    case "enum":
      return v as string;
    case "prod": {
      const t = v as readonly [unknown, unknown];
      return [toPlain(d.a, t[0]), toPlain(d.b, t[1])];
    }
    case "sum": {
      const o = v as { readonly _tag: string; readonly value: unknown };
      return o._tag === "Inl" ? { inl: toPlain(d.a, o.value) } : { inr: toPlain(d.b, o.value) };
    }
    case "option": {
      const o = v as { readonly _tag: string; readonly value?: unknown };
      if (o._tag === "None") return null;
      return d.tagged ? { some: toPlain(d.a, o.value) } : toPlain(d.a, o.value);
    }
    case "result": {
      const o = v as { readonly _tag: string; readonly value?: unknown; readonly error?: unknown };
      return o._tag === "Ok" ? { ok: toPlain(d.a, o.value) } : { error: toPlain(d.e, o.error) };
    }
    case "list":
      return (v as ReadonlyArray<unknown>).map((x) => toPlain(d.a, x));
    case "rec": {
      const o = v as Record<string, unknown>;
      const out: Record<string, JsonValue> = {};
      d.fs.forEach((f, i) => {
        out[f] = toPlain(d.cs[i] as PlainDesc, o[f]);
      });
      return out;
    }
    case "var": {
      const o = v as Record<string, unknown>;
      const i = d.cs.indexOf(o[d.tag] as string);
      const alt = d.alts[i] as RecordDesc;
      const out: Record<string, JsonValue> = { [d.tag]: d.cs[i] as string };
      alt.fs.forEach((f, k) => {
        out[f] = toPlain(alt.cs[k] as PlainDesc, o[f]);
      });
      return out;
    }
  }
}

/** A request: an object with the aggregate id (a non-empty string) under
`idField` and the input fields of `d`. With `commandIdField`, the request may
also carry a command id (a non-empty string) under that name. With
`refusalField`, it may also carry a boolean under that name (ADR-0067: record
a refusal), which needs the command id when true. With `sagaField`, it may
also carry a saga id (a non-empty string, ADR-0067) under that name. */
export function parseRequest(idField: string, d: RecordDesc, j: unknown, commandIdField?: string, refusalField?: string, sagaField?: string): Parsed<Record<string, unknown>> {
  if (!isObject(j)) return fail("", "expected an object");
  const withCommandId = commandIdField !== undefined && has(j, commandIdField);
  const withRefusal = refusalField !== undefined && has(j, refusalField);
  const withSaga = sagaField !== undefined && has(j, sagaField);
  const allowed = [idField, ...d.fs];
  if (withCommandId) allowed.push(commandIdField);
  if (withRefusal) allowed.push(refusalField);
  if (withSaga) allowed.push(sagaField);
  const problem = keyProblem(j, allowed);
  if (problem !== undefined) return fail("", problem);
  const id = j[idField];
  if (typeof id !== "string" || id === "") return fail(idField, "expected a non-empty string");
  const into: Record<string, unknown> = { [idField]: id };
  if (withCommandId) {
    const commandId = j[commandIdField];
    if (typeof commandId !== "string" || commandId === "") return fail(commandIdField, "expected a non-empty string");
    into[commandIdField] = commandId;
  }
  if (withRefusal) {
    const flag = j[refusalField];
    if (typeof flag !== "boolean") return fail(refusalField, "expected a boolean");
    if (flag && !withCommandId) return fail(refusalField, "needs a command id");
    if (flag) into[refusalField] = true;
  }
  if (withSaga) {
    const sagaId = j[sagaField];
    if (typeof sagaId !== "string" || sagaId === "") return fail(sagaField, "expected a non-empty string");
    into[sagaField] = sagaId;
  }
  return fields(d, j, "", into);
}
