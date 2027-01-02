import assert from "node:assert/strict";
import { test } from "node:test";
import { fromFile, merge, toFile, VERSION } from "../../lib/study/backup.ts";
import { joinDone, type Done } from "../../lib/study/done.ts";
import { atHand, WHOLE, type Logged } from "../../lib/study/drilled.ts";
import type { Said } from "../../lib/study/next.ts";
import type { Paper } from "../../lib/study/store.ts";

const T = Date.UTC(2026, 11, 24);
const answer = (at: number, drill: string, more: Partial<Logged> = {}): Logged => ({ drill, result: "right", given: null, at, ...more });
const said = (more: Partial<Said>): Said => ({ v: 1, from: null, far: null, focus: [], scope: null, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null, way: null, grounds: [], set: {}, ...more });
const done = (log: Logged[], more: Partial<Done["kept"]> = {}, s: Said | null = null): Done => ({ kept: { v: 1, piles: {}, met: {}, log, ...more }, said: s });
const nothing = done([]);
const put = (papers: Paper[], store: Paper[]) => [...papers.filter((p) => !store.some((s) => s.id === p.id)), ...store];

/** Two devices that each worked alone, and what both hold after they have heard of each other through the records. */
function meet(a: Done, b: Done) {
  const first = joinDone(a, [], VERSION);
  let papers = first.store;
  let [x, y]: Done[] = [first, b];
  for (let i = 0; i < 3; i++) {
    const at = joinDone(y, papers, VERSION);
    papers = put(papers, at.store);
    const back = joinDone(x, papers, VERSION);
    papers = put(papers, back.store);
    [x, y] = [back, at];
  }
  assert.equal(joinDone(x, papers, VERSION).store.length + joinDone(y, papers, VERSION).store.length, 0, "it comes to rest");
  assert.deepEqual(x.kept.log, y.kept.log);
  assert.deepEqual(x.kept.piles, y.kept.piles);
  assert.deepEqual(x.said, y.said);
  return x;
}

test("answers given on two devices are all there, in their order, once each", () => {
  const same = answer(T, "d.first", { case: "7" });
  const x = meet(done([same, answer(T + 5, "d.a")]), done([same, answer(T + 3, "d.b"), answer(T + 40 * 86_400_000, "d.c")]));
  assert.deepEqual(x.kept.log.map((l) => l.drill), ["d.first", "d.b", "d.a", "d.c"]);
});

test("a pile is as far as on the device where it went further, and cases answered anywhere are met", () => {
  const x = meet(done([answer(T, "f", { case: "1" })], { piles: { p: ["right"], q: ["wrong"] }, met: { f: ["1", "2"] } }), done([answer(T + 1, "f", { case: "3" })], { piles: { p: ["helped", "right"] }, met: { f: ["3"] } }));
  assert.deepEqual(x.kept.piles, { p: ["helped", "right"], q: ["wrong"] });
  assert.deepEqual([...x.kept.met.f].sort(), ["1", "2", "3"]);
});

test("of what a reader said the later stands, field by field", () => {
  const a = said({ from: 0.3, goal: "old", says: { r: { has: true, at: 5 }, s: { has: true, at: 1 } }, later: { r: 100 }, set: { from: 10, goal: 1 } });
  const b = said({ from: 0.6, goal: null, says: { r: { has: false, at: 9 } }, later: { r: 50, t: 70 }, set: { from: 4, goal: 8 } });
  for (const x of [meet(done([], {}, a), done([], {}, b)), meet(done([], {}, b), done([], {}, a))]) {
    assert.equal(x.said!.from, 0.3);
    // Taking a goal back is also something said.
    assert.equal(x.said!.goal, null);
    assert.deepEqual(x.said!.says, { r: { has: false, at: 9 }, s: { has: true, at: 1 } });
    assert.deepEqual(x.said!.later, { r: 100, t: 70 });
  }
});

test("several goals come along to another device, and one that was dropped stays away", () => {
  const a = said({ goal: "subject:groups", also: ["subject:logic"], rest: ["subject:logic"], turns: "one", set: { goal: 1, also: 5, rest: 6, turns: 7 } });
  const b = meet(done([], {}, a), nothing).said!;
  assert.deepEqual([b.goal, b.also, b.rest, b.turns], ["subject:groups", ["subject:logic"], ["subject:logic"], "one"]);
  const c = meet(done([], {}, a), done([], {}, said({ goal: "subject:groups", also: [], rest: [], turns: null, set: { goal: 1, also: 9, rest: 9, turns: 9 } }))).said!;
  assert.deepEqual([c.goal, c.also, c.rest, c.turns], ["subject:groups", [], [], null]);
});

test("the records go into a copy and through the account's own way of joining", () => {
  const a = joinDone(done([answer(T, "d.a")], { piles: { p: ["right"] } }), [], VERSION).store;
  const b = joinDone(done([answer(T + 1, "d.b")], { piles: { p: ["right", "wrong"] } }), [], VERSION).store;
  assert.deepEqual(fromFile(toFile(a)), { papers: a, lost: 0 });
  const both = a.map((p) => merge(undefined, p, b.find((q) => q.id === p.id)!)[0]);
  const x = joinDone(done([], { piles: { p: ["right", "wrong"] } }), both, VERSION);
  assert.deepEqual(x.kept.log.map((l) => l.drill), ["d.a", "d.b"]);
  assert.deepEqual(x.kept.piles.p, ["right", "wrong"]);
});

test("nothing makes no records, and what is not sound is passed over", () => {
  assert.deepEqual(joinDone(nothing, [], VERSION), { ...nothing, store: [] });
  // Whoever only reads a page has drawn cases of its exercises, and answered nothing.
  assert.deepEqual(joinDone(done([], { met: { f: ["1"] } }), [], VERSION).store, []);
  const [p] = joinDone(done([answer(T, "d.a")]), [], VERSION).store;
  const bad = { ...p, things: [...p.things, ...[{ drill: 4 }, null, { drill: "x", result: "right", at: 1e300 }].map((state, i) => ({ id: `b${i}`, at: "", x: 0, y: 0, type: "object" as const, name: "answer", state }))] };
  assert.equal(joinDone(nothing, [bad], VERSION).kept.log.length, 1);
});

test("all answers are kept at hand, the old ones in brief, and the records keep them whole", () => {
  const log = Array.from({ length: WHOLE + 500 }, (_, i) => ({ drill: `d${i % 7}`, case: String(i), result: "right" as const, given: [i], at: 1e12 + i, p: 0.5, ...(i % 2 ? { by: "next" as const } : {}) }));
  const near = atHand(log);
  assert.equal(near.length, log.length);
  assert.deepEqual(near.slice(500), log.slice(500));
  near.slice(0, 500).forEach((l, i) => assert.deepEqual([l.drill, l.case, l.result, l.at, l.by, "given" in l], [log[i].drill, log[i].case, "right", log[i].at, log[i].by, false]));
  // Keeping them again changes nothing, and joining gives back what was given.
  assert.deepEqual(atHand(near), near);
  const { store } = joinDone({ kept: { v: 1, piles: {}, met: {}, log }, said: null }, [], VERSION);
  const back = joinDone({ kept: { v: 1, piles: {}, met: {}, log: near }, said: null }, store, VERSION);
  assert.deepEqual(back.kept.log, log);
  assert.deepEqual(back.store, []);
});

test("the way home follows the chosen goals and a later change of order or pause", () => {
  const goal = "subject:analysis";
  const first = said({
    goal, journey: goal, also: ["subject:rings", "subject:groups"], rest: ["subject:rings"], turns: "one",
    set: { goal: T, journey: T, also: T, rest: T, turns: T },
  });
  const a = done([], {}, first);
  const x = meet(a, nothing).said!;
  assert.equal(x.journey, goal);
  assert.deepEqual(x.also, first.also);
  assert.deepEqual(x.rest, first.rest);
  assert.equal(x.turns, "one");
  const b = done([], {}, said({ rest: [], turns: null, set: { rest: T + 1, turns: T + 1 } }));
  for (const change of [meet(a, b), meet(b, a)]) {
    assert.equal(change.said!.goal, goal);
    assert.deepEqual(change.said!.rest, []);
    assert.equal(change.said!.turns, null);
  }
});
