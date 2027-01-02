// What a reader has answered and said about themselves, as records like everything they write, so that
// a copy holds it and an account keeps it the same on all devices. The pages read and write the short
// form in localStorage (drilled.ts, next.ts), which needs no waiting; store.ts joins the two.
//
// Everything here only grows or is replaced by something later, so two forms can be joined in any
// order and any number of times, and every device comes to the same.
import type { Kept, Logged, Result } from "./drilled";
import type { Said } from "./next";
import type { Paper, Thing } from "./store";

export const DONE = "done:";
/** The answers of one month are a record: only the current one is sent again and again. */
const monthOf = (at: number) => `${DONE}log-${new Date(at).toISOString().slice(0, 7)}`;
const PILES = `${DONE}piles`;
const SAID = `${DONE}said`;

export interface Done {
  kept: Kept;
  said: Said | null;
}

const RESULTS: unknown[] = ["right", "helped", "wrong"] satisfies Result[];
const isRaw = (x: unknown): x is Record<string, unknown> => typeof x === "object" && x !== null && !Array.isArray(x);
const isTexts = (x: unknown): x is string[] => Array.isArray(x) && x.every((y) => typeof y === "string");
// Dates beyond these cannot be written as a month.
const isTime = (x: unknown): x is number => typeof x === "number" && x >= 0 && x < 1e14;
const isLogged = (x: unknown): x is Logged => isRaw(x) && typeof x.drill === "string" && isTime(x.at) && RESULTS.includes(x.result);
const nameOf = (l: Logged) => `${l.at} ${l.drill}${l.case ? `#${l.case}` : ""}`;

/** Every field of what a reader said must stand in `fits`, or it would stay on one device. */
type Field = Exclude<keyof Said, "v" | "set" | "says" | "later">;
const isPart = (x: unknown) => typeof x === "number" && x >= 0 && x <= 1;
const fits: Record<Field, (x: unknown) => boolean> = {
  from: (x) => x === null || isPart(x),
  far: (x) => x === null || (isRaw(x) && Object.values(x).every(isPart)),
  focus: isTexts,
  scope: (x) => x === null || typeof x === "string",
  lacks: isTexts,
  began: (x) => x === null || isTime(x),
  ended: (x) => x === null || isTime(x),
  journey: (x) => x === null || typeof x === "string",
  places: (x) => isRaw(x) && Object.values(x).every((p) => isRaw(p) && typeof p.title === "string" && typeof p.kind === "string"),
  goal: (x) => x === null || typeof x === "string",
  also: isTexts,
  rest: isTexts,
  turns: (x) => x === null || x === "one",
  way: (x) => x === null || typeof x === "string",
  grounds: isTexts,
  fresh: (x) => isRaw(x) && Object.values(x).every(isTime),
  stretch: (x) => x === null || (isRaw(x) && isTime(x.at) && Array.isArray(x.parts) && x.parts.every((p) => isRaw(p) && typeof p.inquiry === "string" && typeof p.kind === "string" && isTexts(p.read))),
};
const FIELDS = Object.keys(fits) as Field[];
const text = (x: unknown) => JSON.stringify(x);
const isNone = (x: unknown) => x === null || x === undefined || (Array.isArray(x) && !x.length) || (isRaw(x) && !Object.keys(x).length);
/** The later of two values; of two from the same time, one that says something, and otherwise always the same one. */
const later = <T>(a: { value: T; at: number }, b: { value: T; at: number }) =>
  a.at !== b.at ? (a.at > b.at ? a : b) : isNone(a.value) !== isNone(b.value) ? (isNone(a.value) ? b : a) : text(a.value) >= text(b.value) ? a : b;
/** Of two forms of a pile the one that has come further. */
const further = (a: Result[], b: Result[]) => (a.length !== b.length ? (a.length > b.length ? a : b) : text(a) >= text(b) ? a : b);

/** Everything known on either side, and the records that have to be stored for it. Records that lack nothing are not among them. */
export function joinDone(here: Done, papers: Paper[], form: number): Done & { store: Paper[] } {
  const log = new Map(here.kept.log.filter(isLogged).map((l) => [nameOf(l), l]));
  const piles = { ...here.kept.piles };
  // Which cases a page has drawn is not worth a record: that happens to whoever only reads. Those answered elsewhere count as met.
  const met = Object.fromEntries(Object.entries(here.kept.met).map(([k, v]) => [k, [...v]]));
  const oldest = log.size ? Math.min(...[...log.values()].map((l) => l.at)) : 0;
  const said: Said = { v: 1, from: null, far: null, focus: [], scope: null, lacks: [], began: null, ended: null, goal: null, journey: null, also: [], rest: [], turns: null, way: null, grounds: [], fresh: {}, stretch: null, ...here.said, says: { ...here.said?.says }, later: { ...here.said?.later }, set: { ...here.said?.set } };

  for (const p of papers)
    for (const t of p.things) {
      if (t.type !== "object") continue;
      const s = t.state;
      if (t.name === "answer" && isLogged(s)) {
        if (s.case && s.at >= oldest && !log.has(nameOf(s))) met[s.drill] = [...new Set([...(met[s.drill] ?? []), s.case])];
        log.set(nameOf(s), s);
      }
      else if (t.name === "pile" && Array.isArray(s) && s.every((r) => RESULTS.includes(r))) piles[t.id] = piles[t.id] ? further(piles[t.id], s as Result[]) : (s as Result[]);
      else if (t.name === "says" && isRaw(s) && typeof s.has === "boolean" && isTime(s.at)) {
        const id = t.id.slice(5);
        const mine = said.says[id];
        if (!mine || s.at > mine.at || (s.at === mine.at && s.has)) said.says[id] = { has: s.has, at: s.at };
      } else if (t.name === "later" && isTime(s)) {
        const id = t.id.slice(6);
        said.later[id] = Math.max(said.later[id] ?? 0, s);
      } else if (t.name === "field" && isRaw(s) && isTime(s.at) && FIELDS.includes(t.id as Field) && fits[t.id as Field](s.value)) {
        const f = t.id as Field;
        const best = later<unknown>({ value: said[f], at: said.set[f] ?? 0 }, { value: s.value, at: s.at });
        Object.assign(said, { [f]: best.value });
        if (best.at) said.set[f] = best.at;
      }
    }

  // What the records should hold, and which of them do not yet.
  const want = new Map<string, Map<string, [name: string, state: unknown]>>();
  const add = (paper: string, id: string, name: string, state: unknown) => {
    const all = want.get(paper) ?? new Map<string, [string, unknown]>();
    want.set(paper, all.set(id, [name, state]));
  };
  for (const [id, l] of log) add(monthOf(l.at), id, "answer", l);
  for (const [id, r] of Object.entries(piles)) add(PILES, id, "pile", r);
  for (const [r, s] of Object.entries(said.says)) add(SAID, `says:${r}`, "says", s);
  for (const [r, until] of Object.entries(said.later)) add(SAID, `later:${r}`, "later", until);
  for (const f of FIELDS) if (!isNone(said[f]) || said.set[f]) add(SAID, f, "field", { value: said[f], at: said.set[f] ?? 0 });

  const store: Paper[] = [];
  for (const [id, all] of want) {
    const p = papers.find((x) => x.id === id);
    const known = new Map(p?.things.map((t) => [t.id, t]));
    let changed = false;
    for (const [key, [name, state]] of all) {
      const t = known.get(key);
      if (t?.type === "object" && t.name === name && text(t.state) === text(state)) continue;
      known.set(key, { id: key, at: "", x: 0, y: 0, type: "object", name, state } satisfies Thing);
      changed = true;
    }
    if (changed) store.push({ v: form, id, title: "Exercises", strokes: [], things: [...known.values()], made: p?.made ?? Date.now(), changed: Date.now() });
  }
  const some = FIELDS.some((f) => !isNone(said[f]) || said.set[f]) || !!Object.keys(said.says).length || !!Object.keys(said.later).length;
  return { kept: { v: 1, piles, met, log: [...log.values()].sort((a, b) => a.at - b.at) }, said: some ? said : null, store };
}
