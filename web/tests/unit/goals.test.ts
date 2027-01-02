// Several goals at once, played from the first step to the last on the real plan.
import assert from "node:assert/strict";
import { test } from "node:test";
import "../../scripts/hooks.mjs";
import type { Logged } from "../../lib/study/drilled.ts";
import type { NextData, Said } from "../../lib/study/next.ts";
import type { Belief } from "../../lib/study/known.ts";
import type { Step } from "../../lib/study/works.ts";
import { d as real, now, said, sure } from "./real.ts";

const { endingOf } = await import("../../lib/ending.ts");
const { addGoal, dropGoal, goalsOf, lanesOf, RUN } = await import("../../lib/study/goals.ts");
const { choose, holds, inStretch, left, onLast, onWay, plannedBy, scopeOf, today } = await import("../../lib/study/next.ts");
const { journey, pathOf } = await import("../../lib/study/path.ts");
const { compose, over, progress } = await import("../../lib/study/stretch.ts");
const { legs, wayTo } = await import("../../lib/study/way.ts");
const { chapterOf } = await import("../../lib/study/works.ts");

const MINUTE = 60_000;
const want = (...all: string[]) => said({ goal: all[0], also: all.slice(1) });
const entries = (...ids: string[]) => ({ ...real, endings: Object.fromEntries(ids.map((id) => [id, endingOf(id)!])) }) as NextData;

interface Told {
  s: Said;
  has: Set<number>;
  log: Logged[];
  at: number;
}
const begin = (s: Said, has: Iterable<number> = []): Told => ({ s, has: new Set(has), log: [], at: now });
/** Does what is proposed, once: a reading with a question on its page, or an entry. Null if nothing is left. */
function step(d: NextData, t: Told): number | string | null {
  const b = sure((i) => t.has.has(i));
  const [of, entry] = [onWay(d, b, t.log, t.s, t.at), onLast(d, b, t.log, t.s, t.at)];
  assert.ok(of === null || entry === null);
  t.at += MINUTE;
  if (entry) {
    entry.on.forEach((i) => assert.ok(t.has.has(i), entry.id));
    t.s.says[entry.id] = { has: true, at: t.at };
    return entry.id;
  }
  if (of === null) return null;
  const r = d.readings[of];
  assert.ok(!t.has.has(of) && r.needs.every((j) => t.has.has(j)), r.id);
  t.has.add(of);
  if (r.questions.length) t.log.push({ drill: r.questions[0].id, result: "right", given: null, at: t.at });
  else t.s.says[r.id] = { has: true, at: t.at };
  return of;
}
/** Goes on to the end. */
function play(d: NextData, t: Told, most = 2000): (number | string)[] {
  const out: (number | string)[] = [];
  for (let x = step(d, t); x !== null && out.length < most; x = step(d, t)) out.push(x);
  return out;
}
const union = (d: NextData, ...all: string[]) => new Set(all.flatMap((g) => [...wayTo(d, g)]));
/** The longest time that a goal waited for a step while anything of it was left. */
function waited(walk: (number | string)[], way: Set<number>): number {
  const at = walk.flatMap((x, k) => (way.has(x as number) ? [k] : []));
  return Math.max(at[0], ...at.slice(1).map((k, n) => k - at[n] - 1));
}

test("nothing in common: the goals take turns, and an inquiry is not torn apart", () => {
  const [a, b] = ["subject:logic", "subject:combinatorics"];
  const walk = play(real, begin(want(a, b))) as number[];
  const [x, y] = [wayTo(real, a), wayTo(real, b)];
  assert.ok(![...x].some((i) => y.has(i)));
  assert.equal(walk.length, x.size + y.size);
  // While both are open none waits longer than one turn of the other.
  const both = walk.slice(0, 1 + Math.min(walk.findLastIndex((i) => x.has(i)), walk.findLastIndex((i) => y.has(i))));
  for (const way of [x, y]) assert.ok(waited(both, way) <= RUN + 2, `${waited(both, way)}`);
  // No turn ends after one reading, if its inquiry had more to give.
  for (let k = 1; k < both.length - 1; k++) {
    const [p, q, r] = [k - 1, k, k + 1].map((n) => real.readings[both[n]].inquiry);
    const more = both.slice(k + 1).some((i) => real.readings[i].inquiry === q && real.readings[i].needs.every((j) => both.slice(0, k + 1).includes(j)));
    assert.ok(p === q || q === r || !more, real.readings[both[k]].id);
  }
});

test("something in common: it is read once, it counts for both, and both get something of their own soon", () => {
  const [a, b] = ["subject:linear", "subject:analysis"];
  const t = begin(want(a, b));
  const both = [...wayTo(real, a)].filter((i) => wayTo(real, b).has(i));
  const walk = play(real, t);
  assert.deepEqual(new Set(walk), union(real, a, b));
  assert.equal(walk.length, union(real, a, b).size);
  assert.ok(both.includes(walk[0] as number));
  for (const [own, other] of [[a, b], [b, a]]) assert.ok(walk.findIndex((i) => wayTo(real, own).has(i as number) && !wayTo(real, other).has(i as number)) < 12, own);
});

test("one goal inside another costs nothing and comes first", () => {
  const s = want("subject:groups", "sylow");
  const walk = play(real, begin(s));
  assert.deepEqual(new Set(walk), wayTo(real, "subject:groups"));
  assert.deepEqual(new Set(walk.slice(0, wayTo(real, "sylow").size)), wayTo(real, "sylow"));
  assert.deepEqual(lanesOf(real, goalsOf(s), "straight").map((l) => l.within), [["sylow"]]);
  assert.equal(lanesOf(real, ["sylow", "sylow"], "straight").length, 1);
});

test("three subjects, five subjects, and a long list of questions: every goal is reached, and none waits for long", () => {
  for (const all of [["subject:groups", "subject:rings", "subject:analysis"], ["subject:groups", "subject:topology", "subject:logic", "subject:numbers", "subject:geometry"], real.inquiries.slice(0, 12).map((q) => q.id)]) {
    const walk = play(real, begin(want(...all)));
    assert.equal(new Set(walk).size, walk.length);
    assert.equal(walk.length, union(real, ...all).size);
    const open = lanesOf(real, all, "straight");
    for (const l of open) assert.ok(waited(walk, l.way) <= (RUN + 2) * open.length, `${l.goal}: ${waited(walk, l.way)}`);
  }
});

test("one after the other, a goal that rests, and one that goes on", () => {
  const [a, b, c] = ["subject:logic", "subject:combinatorics", "subject:topology"];
  const inRow = play(real, begin({ ...want(a, b), turns: "one" })) as number[];
  assert.ok(inRow.slice(0, wayTo(real, a).size).every((i) => wayTo(real, a).has(i)));
  const t = begin({ ...want(a, b, c), rest: [b] });
  const only = play(real, t) as number[];
  assert.deepEqual(new Set(only), union(real, a, c));
  const still = { ...want(a, b), rest: [a, b] };
  assert.deepEqual([choose(real, sure(() => false), [], still, now), compose(real, sure(() => false), [], still, now).parts], [[], []], "all rest: nothing new");
  assert.ok(!today(real, sure(() => false), [], still, now, 60).some((i) => i.kind === "read"));
  t.s.rest = [];
  assert.equal(play(real, t).length, [...wayTo(real, b)].filter((i) => !only.includes(i)).length);
});

test("a goal that comes later has the next turn, and nothing is read again", () => {
  const t = begin(want("subject:groups"));
  play(real, t, 20);
  const had = new Set(t.has);
  addGoal(t.s, "subject:combinatorics");
  const next = play(real, t, 5) as number[];
  assert.ok(next.some((i) => wayTo(real, "subject:combinatorics").has(i)));
  assert.ok(!next.some((i) => had.has(i)));
  dropGoal(t.s, "subject:groups");
  assert.deepEqual(goalsOf(t.s), ["subject:combinatorics"]);
  assert.ok((play(real, t) as number[]).every((i) => wayTo(real, "subject:combinatorics").has(i)));
});

test("whoever has the common part, or all of one goal, begins with the rest", () => {
  const [a, b] = ["subject:linear", "subject:analysis"];
  const both = [...wayTo(real, a)].filter((i) => wayTo(real, b).has(i));
  assert.ok(!play(real, begin(want(a, b), both)).some((i) => both.includes(i as number)));
  const t = begin(want(a, b), wayTo(real, a));
  assert.deepEqual(new Set(play(real, t)), new Set([...wayTo(real, b)].filter((i) => !wayTo(real, a).has(i))));
});

test("what is put off holds up neither goal", () => {
  const [a, b] = ["subject:logic", "subject:combinatorics"];
  const s = want(a, b);
  const first = onWay(real, sure(() => false), [], s, now)!;
  s.later[real.readings[first].id] = now + 1e9;
  const next = onWay(real, sure(() => false), [], s, now);
  assert.ok(next !== null && next !== first);
});

test("entries of the library beside a subject and beside one another", () => {
  const [x, y] = ["grp.nilpotent.closure-properties", "grp.nilpotent.central-quotient-criterion"];
  const d = entries(x, y);
  const [a, b] = [`atom:${x}`, `atom:${y}`];
  // The second needs the first here, so the first is a stop on the way.
  const inner = d.endings![y].last.some((e) => e.id === x);
  assert.equal(lanesOf(d, [a, b], "straight").length, inner ? 1 : 2);
  for (const all of [[a, b], [a, "subject:combinatorics"], ["subject:topology", b, a]]) {
    const t = begin(want(...all));
    const walk = play(d, t);
    const last = new Set(all.flatMap((q) => d.endings![q.slice(5)]?.last.map((e) => e.id) ?? []));
    assert.equal(walk.length, union(d, ...all).size + last.size);
    const j = journey(d, sure(() => false), [], want(...all), now)!;
    assert.equal(j.steps.length, walk.length);
    assert.equal(j.steps.filter((q) => q.state === "now").length, 1);
    j.ties.forEach((q) => assert.ok(j.steps[q.to].height < j.steps[q.from].height && j.steps[q.from].for.every((g) => j.steps[q.to].for.includes(g)), "what a goal needs serves it"));
  }
});

test("the page: one thing to read now, the other goals as the other choices, a path for each goal", () => {
  const all = ["subject:groups", "subject:topology", "subject:combinatorics"];
  const s = want(...all);
  const b = sure(() => false);
  const x = choose(real, b, [], s, now);
  assert.equal(x.length, 3);
  for (const g of all) assert.ok(x.some((i) => wayTo(real, g).has(i)), g);
  assert.equal(today(real, b, [], s, now, 30).filter((i) => i.kind === "read").length, 1);
  const paths = all.map((g) => pathOf(real, b, [], s, now, 30, g)!);
  assert.equal(paths.filter((p) => p.stations.some((q) => q.state === "now")).length, all.filter((g) => wayTo(real, g).has(x[0])).length);
  assert.deepEqual(new Set(scopeOf(real, "goals", s, []).among.flatMap((is, i) => (is ? [i] : []))), union(real, ...all));
});

test("the next weeks hold something of every goal and are walked to the end", () => {
  const s = want("subject:groups", "subject:topology", "subject:combinatorics");
  const t = begin(s);
  t.s.stretch = compose(real, sure(() => false), [], s, now);
  const own = t.s.stretch.parts.flatMap((p) => p.read);
  assert.equal(own.length, 12);
  for (const g of goalsOf(s)) assert.ok(own.some((id) => wayTo(real, g).has(real.readings.findIndex((r) => r.id === id))), g);
  for (let k = 0; k < 12; k++) {
    const b = sure((i) => t.has.has(i));
    assert.equal(inStretch(real, b, t.log, t.s, t.at), onWay(real, b, t.log, t.s, t.at), `${k}`);
    step(real, t);
  }
  const b = sure((i) => t.has.has(i));
  assert.equal(inStretch(real, b, t.log, t.s, t.at), null);
  assert.ok(progress(real, b, t.log, t.s, t.at)!.reached);
  t.s.set.also = t.s.stretch.at + 1;
  assert.ok(!holds(t.s) && over(real, b, t.log, t.s, t.at), "another goal, another plan");
});

test("everything and something besides is that something, and old data still says what it said", () => {
  assert.deepEqual(goalsOf(want("all", "sylow")), ["sylow"]);
  const s = said({ goal: "all" });
  addGoal(s, "sylow");
  assert.deepEqual(goalsOf(s), ["sylow"]);
  addGoal(s, "all");
  assert.deepEqual([goalsOf(s), s.also], [["all"], []]);
  assert.deepEqual(goalsOf({ goal: "sylow" }), ["sylow"]);
});

test("a journey made at /way: its order, its larger texts in their places, and no turns of our own", () => {
  const [a, b] = ["subject:groups", "subject:logic"];
  const s: Said = { ...want(a, b), journey: a };
  // An order that our own rules would not give: all of the second goal first.
  const readings = [...new Set([b, a].flatMap((g) => legs(real, g, "straight").flatMap((l) => l.read)))];
  const text: Step = { id: "page:/inquiry/x/1", href: "/inquiry/x/1", title: "x", question: "", minutes: 20 };
  const steps = [...readings.slice(0, 2), text, ...readings.slice(2)];
  const d: NextData = { ...real, journey: { of: plannedBy(s), steps } };
  const nothing = sure(() => false);
  assert.notEqual(onWay({ ...d, journey: undefined }, nothing, [], s, now), readings[0], "the test can tell the two orders apart");
  const two = sure((i) => readings.slice(0, 2).includes(i));
  const kinds = (b: Belief, minutes: number) => today(d, b, [], s, now, minutes).flatMap((x) => (x.kind === "read" ? [x.of] : x.kind === "work" ? [chapterOf(x.place.work, x.place.chapter)] : []) as (number | string)[]);
  assert.deepEqual(kinds(nothing, 30), [readings[0]]);
  assert.deepEqual(kinds(two, 30), [text.id]);
  assert.deepEqual(kinds(two, 60), [text.id, readings[2]]);
  s.says[text.id] = { has: true, at: now };
  assert.deepEqual(kinds(two, 30), [readings[2]]);
  assert.deepEqual(compose(d, two, [], s, now).parts.flatMap((p) => p.read).toSorted(), readings.slice(2, 14).map((i) => real.readings[i].id).toSorted());
  // What the reader says of a reading counts for more than what the answers suggest, as it does at /way.
  s.says[real.readings[readings[0]].id] = { has: false, at: now };
  assert.deepEqual(kinds(two, 30), [readings[0]]);
  s.later[real.readings[readings[0]].id] = now + 1;
  assert.deepEqual(kinds(two, 30), [readings[2]]);
  // Other goals than those it was worked out for, or a goal set at /next: then it does not hold.
  assert.equal(left(d, two, [], { ...s, turns: "one" }, now), null);
  assert.equal(left(d, two, [], { ...s, journey: null }, now), null);
  const all: Said = { ...s, later: {}, says: Object.fromEntries(steps.map((x) => [typeof x === "number" ? real.readings[x].id : x.id, { has: true, at: now }])) };
  assert.deepEqual(kinds.call(null, sure(() => true), 30), []);
  assert.deepEqual(left(d, sure(() => true), [], all, now), []);
});
