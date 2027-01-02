import assert from "node:assert/strict";
import { test } from "node:test";
import type { Logged } from "../../lib/study/drilled.ts";
import { DAY } from "../../lib/study/known.ts";
import { ask } from "../../lib/study/known.ts";
import { again, beliefOf, choose, doubtful, due, evidence, rests, scopeOf, today, type NextData, type Pooled, type Said } from "../../lib/study/next.ts";

/** Two subjects: a chain of six readings, and one of four whose first needs the second reading of the other. */
const chain = (t: string, tree: number, n: number, from: number, first: number[]) =>
  Array.from({ length: n }, (_, i) => ({
    id: `${t}/${i}`,
    slug: `${t}.${i}`,
    href: `/read/${t}.${i}`,
    written: true,
    title: `${t} ${i}`,
    plain: `${t} ${i}`,
    inquiry: `${t}${Math.floor(i / 3)}`,
    role: "spine" as const,
    needs: i ? [from + i - 1] : first,
    because: (i ? [from + i - 1] : first).map((j) => `reason ${j}`),
    tree,
    opens: n - i - 1,
    minutes: 20,
    recall: true,
    questions: [0, 1].map((k) => ({ id: `${t}${i}/${k}`, guess: 0.2, needs: [], hard: 2 as const })),
    at: [0, 0] as [number, number],
  }));
const readings = [...chain("a", 0, 6, 0, []), ...chain("b", 1, 4, 6, [1])];
const d: NextData = {
  subjects: [
    { id: "a", title: "A" },
    { id: "b", title: "B" },
  ],
  readings,
  further: [],
  inquiries: [],
  ideas: [],
  grounds: [],
  owner: Object.fromEntries(readings.flatMap((r, i) => r.questions.map((q) => [q.id, i]))),
  devs: {},
  background: [],
};
const said = (more: Partial<Said> = {}): Said => ({ v: 1, from: null, far: {}, focus: [], scope: null, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null, way: null, grounds: [], set: {}, ...more });
const now = Date.UTC(2026, 11, 25, 12);
const log = (drill: string, days: number, result: Logged["result"] = "right", by?: "next"): Logged => ({ drill, result, given: null, at: now - days * DAY, ...(by ? { by } : {}) });
const names = (among: boolean[]) => among.flatMap((x, i) => (x ? [readings[i].id] : [])).join(" ");

test("an assessment asks only about what it is for", () => {
  assert.equal(names(scopeOf(d, "tree:b", said(), []).among), "a/0 a/1 b/0 b/1 b/2 b/3");
  assert.equal(names(scopeOf(d, "before:b", said(), []).among), "a/0 a/1 b/0");
  assert.equal(names(scopeOf(d, "inquiry:b0", said(), []).among), "a/0 a/1 b/0 b/1 b/2");
  assert.equal(names(scopeOf(d, "check:a", said(), [log("a0/0", 3)]).among), "a/0 a/1");
  assert.equal(names(scopeOf(d, "all", said({ focus: ["b"] }), []).among), "a/0 a/1 b/0 b/1 b/2 b/3");
  assert.equal(scopeOf(d, "all", said(), []).among.every(Boolean), true);
});

test("what one wants to study now comes first", () => {
  const l = [0, 1].flatMap((i) => [log(`a${i}/0`, 1, "right", "next"), log(`a${i}/1`, 1, "right", "next")]);
  for (const id of ["a", "b"]) {
    const s = said({ focus: [id] });
    assert.equal(readings[choose(d, beliefOf(d, l, s, now), l, s, now)[0]].tree, id === "a" ? 0 : 1);
  }
});

test("an old answer says less, and work on what stands on it keeps a reading alive", () => {
  const weight = (l: Logged[]) => evidence(d, l, said(), now)[0].weight!;
  assert.ok(weight([log("a0/0", 1, "right", "next")]) > weight([log("a0/0", 200, "right", "next")]));
  const alone = rests(d, [log("a0/0", 10)])[0]!;
  const used = rests(d, [log("a0/0", 10), log("a1/0", 2)])[0]!;
  assert.ok(used.due > alone.due);
});

test("answers count as learned here from the first one on the reading's own page", () => {
  const l = [log("a0/0", 9, "wrong", "next"), log("a0/0", 8), log("a0/1", 2, "right", "next"), log("a1/0", 2, "right", "next")];
  const e = evidence(d, l, said(), now);
  assert.deepEqual(e.map((x) => [x.of, x.answer, x.after ?? false]), [[0, "wrong", false], [0, "right", true], [0, "right", true], [1, "right", false]]);
  // The miss from before reading does not weigh on what is there now.
  assert.ok(beliefOf(d, l, said({ far: { a: 0, b: 0 } }), now).held[0] > 0.85);
});

test("an hour holds more than a quarter of one, and begins with what is about to be lost", () => {
  const l = [0, 1, 2, 3].flatMap((i) => [log(`a${i}/0`, 40, "right", "next"), log(`a${i}/1`, 40, "right", "next")]);
  const s = said({ far: { a: 0.6 } });
  const b = beliefOf(d, l, s, now);
  const kinds = (m: number) => today(d, b, l, s, now, m).map((x) => x.kind);
  assert.equal(kinds(15)[0], "back");
  assert.equal(kinds(15).filter((k) => k === "back").length, 2);
  assert.ok(kinds(60).filter((k) => k === "back").length > 2);
  assert.ok(kinds(15).includes("read"));
  assert.ok(!kinds(15).includes("write") && kinds(60).includes("write"));
  assert.ok(due(d, b, l, now).length >= 4);
});

test("before a subject that builds on another there are a few questions, and none before one that builds on nothing", () => {
  const first = (s: Said) => today(d, beliefOf(d, [], s, now), [], s, now, 30)[0];
  assert.equal(first(said({ focus: ["a"] })).kind, "read");
  const s = said({ focus: ["b"], says: { "a/0": { has: true, at: 1 }, "a/1": { has: true, at: 1 } } });
  assert.deepEqual(first(s), { kind: "assess", scope: "before:b", why: "begin" });
});

test("a check follows the work: after twelve readings, or after four weeks, and never before anything was answered", () => {
  const s = said({ ended: now - 40 * DAY });
  const readings = chain("a", 0, 12, 0, []);
  const long: NextData = { ...d, readings, owner: Object.fromEntries(readings.flatMap((r, i) => r.questions.map((q) => [q.id, i]))) };
  const at = (l: Logged[], x = s) => doubtful(long, beliefOf(long, l, x, now), l, x, now);
  const read = (n: number, days: number) => Array.from({ length: n }, (_, i) => log(`a${i}/0`, days));
  assert.equal(at(read(12, 1), said({ ended: now - 3 * DAY })), 0);
  assert.equal(at(read(11, 1), said({ ended: now - 3 * DAY })), null);
  assert.equal(at(read(1, 1)), 0);
  assert.equal(at([]), null);
  // What was read before the last assessment does not count again.
  assert.equal(at(read(12, 60), said({ ended: now - 3 * DAY })), null);
  // But after a pause of weeks one is asked what has stayed.
  assert.equal(at(read(12, 60)), 0);
});

test("coming back asks something new: the same purpose after a mistake, another after a success", () => {
  const q = (id: string, purpose: string, hard: 1 | 2 | 3, needs: string[] = []): Pooled => ({ id, purpose, hard, needs });
  const pool = [q("p1", "p", 1), q("p2", "p", 2), q("r1", "r", 2), q("r2", "r", 3), q("m", "s", 2, ["matrices"])];
  assert.equal(again(pool, [log("p1", 5, "wrong")], [], now)!.id, "p2");
  const after = again(pool, [log("p1", 5)], ["matrices"], now)!;
  assert.equal(after.purpose, "r");
  // Everything was asked: the oldest comes again, and never the last one.
  const all = ["p1", "p2", "r1", "r2"].map((id, i) => log(id, 40 - 10 * i));
  assert.notEqual(again(pool, all, ["matrices"], now)!.id, "r2");
  assert.equal(again([q("x", "s", 1, ["matrices"])], [], ["matrices"], now), null);
});

test("an assessment begins in the subject the reader named, with something they probably have", () => {
  const first = (s: Said, name = "all") => {
    const scope = scopeOf(d, name, s, []);
    const at = ask(beliefOf(d, [], s, now), scope.among, d.readings.map(() => 0.25), 0, scope);
    return at === null ? null : d.subjects[d.readings[at].tree].id;
  };
  for (const id of ["a", "b"]) {
    const far = { a: 0, b: 0, [id]: 0.7 };
    assert.equal(first(said({ far })), id);
    assert.equal(first(said({ far }), `tree:${id}`), id);
  }
  // Of two they have begun, the one they want to study now.
  assert.equal(first(said({ far: { a: 0.3, b: 1 }, focus: ["a"] })), "a");
  // Nothing begun there: what it needs comes first, as before.
  assert.equal(scopeOf(d, "tree:b", said({ far: { a: 0.5, b: 0 } }), []).first, undefined);
});
