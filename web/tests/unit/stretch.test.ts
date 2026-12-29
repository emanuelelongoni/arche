import assert from "node:assert/strict";
import { test } from "node:test";
import type { Logged } from "../../lib/study/drilled.ts";
import { DAY } from "../../lib/study/known.ts";
import { beliefOf, choose, evidence, inStretch, partsOf, today, type Said } from "../../lib/study/next.ts";
import { compose, nearness, over, progress } from "../../lib/study/stretch.ts";
import { EVERYTHING } from "../../lib/study/way.ts";
import { d, now, said, sure } from "./real.ts";

const subject = (of: number) => d.subjects[d.readings[of].tree].id;
const parts = (s: Said) => partsOf(d, s.stretch!);
/** Answers of somebody who has read these, two for each. */
const log = (read: number[], days: number): Logged[] => read.flatMap((i) => d.readings[i].questions.slice(0, 2).map((q) => ({ drill: q.id, result: "right" as const, given: null, at: now - days * DAY })));
const spoken = (...ids: string[]) => Object.fromEntries(ids.map((id) => [id, { has: true, at: now - DAY }]));

test("whoever one is, the goal for the next weeks is new, fits in them, and each reading comes after what it needs", () => {
  const minds = [() => false, (i: number) => d.readings[i].needs.length === 0, (i: number) => d.readings[i].tree === 0, (i: number) => subject(i) === "topology"];
  for (const has of minds)
    for (const s of [said({ goal: EVERYTHING }), said({ focus: ["groups"] }), said({ focus: ["groups", "topology"] }), said({ goal: "sylow" }), said({ goal: "subject:rings" })]) {
      const b = sure(has);
      const x = { ...s, stretch: compose(d, b, [], s, now) };
      const read = parts(x).flatMap((p) => p.read);
      const what = `${s.goal ?? s.focus}, ${read.map((i) => d.readings[i].id).join(" ")}`;
      assert.ok(read.length >= 5 && read.length <= 12, what);
      assert.equal(new Set(read).size, read.length, what);
      read.forEach((i, k) => {
        assert.ok(!has(i), what);
        assert.ok(d.readings[i].needs.every((j) => has(j) || read.slice(0, k).includes(j)), `${what}: ${d.readings[i].id} stands on nothing`);
      });
      const next = inStretch(d, b, [], x, now)!;
      assert.ok(d.readings[next].needs.every(has), what);
      assert.equal(choose(d, b, [], x, now)[0], next, what);
    }
});

test("to study everything is mainly one thing and what goes on from it, with something close to it and something far away", () => {
  const s = said({ goal: EVERYTHING });
  const p = parts({ ...s, stretch: compose(d, sure((i) => d.readings[i].needs.length === 0), [], s, now) });
  assert.deepEqual(p.map((x) => x.kind), ["main", "deeper", "near", "far"]);
  const [main, , near, far] = p;
  assert.ok(main.read.length > near.read.length);
  assert.notEqual(subject(far.read[0]), subject(main.read[0]));
  const close = nearness(d).of;
  assert.ok(close(main.inquiry, near.inquiry) > close(main.inquiry, far.inquiry));
});

test("closeness goes both ways, and lies between nothing and one", () => {
  const { of } = nearness(d);
  const q = d.inquiries.map((x) => x.id);
  for (const a of q) for (const b of q) assert.ok(of(a, b) === of(b, a) && of(a, b) >= 0 && of(a, b) <= 1, `${a} ${b}`);
});

test("the goal stays until it is reached or the reader wants something else", () => {
  const b = sure(() => false);
  const s = said({ goal: "sylow" });
  const x = { ...s, stretch: compose(d, b, [], s, now - 5 * DAY) };
  assert.equal(over(d, b, [], x, now), false);
  assert.equal(over(d, b, [], { ...x, goal: EVERYTHING, set: { goal: now - DAY } }, now), true);
  // Reached: first one is asked what has stayed, and only then there is another.
  const all = parts(x).flatMap((p) => p.read);
  const has = sure((i) => all.includes(i));
  const l = log(all, 1);
  assert.equal(inStretch(d, has, l, x, now), null);
  assert.equal(over(d, has, l, x, now), false);
  const check = today(d, has, l, x, now, 60).find((i) => i.kind === "assess");
  assert.ok(check?.kind === "assess" && check.why === "reached" && check.scope === "stretch");
  assert.equal(over(d, has, l, { ...x, ended: now }, now), true);
});

test("progress says what is done and what is left, of these weeks and of the whole", () => {
  const s = said({ goal: "subject:groups" });
  const x = { ...s, stretch: compose(d, sure(() => false), [], s, now - DAY) };
  const [first, second] = parts(x).flatMap((p) => p.read);
  const b = sure((i) => i === first);
  const p = progress(d, b, log([first], 0.5), x, now)!;
  assert.equal(p.done, 1);
  assert.equal(p.parts[0].read[0].state, "done");
  assert.equal(p.parts.flatMap((y) => y.read).find((r) => r.state === "now")?.of, second);
  assert.equal(p.minutes, parts(x).flatMap((y) => y.read).slice(1).reduce((n, i) => n + d.readings[i].minutes, 0));
  assert.equal(p.reached, false);
  assert.equal(p.whole.reduce((n, w) => n + w.had, 0), 1);
  assert.equal(progress(d, b, [], { ...x, later: { [d.readings[second].id]: now + DAY } }, now)!.parts.flatMap((y) => y.read).find((r) => r.of === second)?.state, "off");
});

test("from scratch, what was answered and said before does not count there, and does elsewhere", () => {
  const [a, t] = ["groups", "topology"].map((id) => d.readings.findIndex((r, i) => subject(i) === id && r.questions.length > 1));
  const l = log([a, t], 3);
  const s = said({ far: { groups: 0.8, topology: 0.8 }, says: spoken(d.readings[a].id, d.readings[t].id) });
  const of = (x: Said) => new Set(evidence(d, l, x, now).map((e) => e.of));
  assert.deepEqual([of(s).has(a), of(s).has(t)], [true, true]);
  const anew = { ...s, fresh: { groups: now } };
  assert.deepEqual([of(anew).has(a), of(anew).has(t)], [false, true]);
  assert.ok(beliefOf(d, l, anew, now).held[a] < beliefOf(d, l, s, now).held[a] - 0.3);
});
