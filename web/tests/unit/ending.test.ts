// "I want to get here", for any entry of the library: the readings that lead there, and the entries behind them.
import assert from "node:assert/strict";
import { test } from "node:test";
import "../../scripts/hooks.mjs";
import type { NextData } from "../../lib/study/next.ts";
import type { Ending } from "../../lib/study/way.ts";
import { d as real, now, said, sure } from "./real.ts";

const { endingOf } = await import("../../lib/ending.ts");
const { atomTexts, home, incoming } = await import("../../lib/repo.ts");
const { scopeOf, today } = await import("../../lib/study/next.ts");
const { aim, aims, journey, offer, pathOf } = await import("../../lib/study/path.ts");
const { compose } = await import("../../lib/study/stretch.ts");

const none = sure(() => false);
const every = sure(() => true);
/** Some of all entries, from every part of the library. */
const some = [...atomTexts()].flatMap(([id], i) => (i % 150 || home(id) !== id ? [] : [id]));
const to = (id: string) => ({ goal: `atom:${id}`, d: { ...real, endings: { [id]: endingOf(id)! } } as NextData, end: endingOf(id)! });
const met = (end: Ending) => Object.fromEntries(end.last.map((e) => [e.id, { has: true, at: now }]));

test("every entry can be an aim, and its way ends there", () => {
  const kinds = new Set<string>();
  for (const id of some) {
    const { goal, d, end } = to(id);
    kinds.add(!end.last.length ? "in a reading" : end.on.length ? "behind readings" : "entries only");
    if (end.last.length) assert.equal(end.last.at(-1)!.id, id);
    end.last.forEach((e, k) => e.needs.forEach((n) => assert.ok(n.to < k, `${id}: ${e.id}`)));
    assert.ok(aim(d, goal)!.why && offer(d, none, [], said(), goal)!.minutes > 0, id);

    const begun = pathOf(d, none, [], said({ goal }), now)!;
    assert.equal(begun.reached, false, id);
    assert.equal(begun.last.some((e) => e.now), !end.on.length, `${id}: the readings come first`);
    // All readings are read: now the entries come, one by one, and nothing else.
    const behind = said({ goal });
    const p = pathOf(d, every, [], behind, now)!;
    assert.equal(p.reached, !end.last.length, id);
    if (end.last.length) {
      assert.ok(p.now.some((x) => x.kind === "step" && x.step.id === end.last[0].id) && !p.now.some((x) => x.kind === "read"), id);
      assert.deepEqual(compose(d, every, [], behind, now).parts, []);
    }
    assert.ok(pathOf(d, every, [], said({ goal, says: met(end) }), now)!.reached, id);
  }
  assert.equal(kinds.size, 3);
});

test("a proof leads to what it proves, and a name that does not exist is no aim", () => {
  const [id] = some.filter((x) => incoming(x).proofs.length);
  assert.equal(endingOf(incoming(id).proofs[0])!.id, id);
  assert.equal(endingOf("no.such.entry"), null);
  assert.equal(aim(real, "atom:no.such.entry"), null);
  assert.equal(journey(real, none, [], said({ goal: "atom:no.such.entry" }), now), null);
});

test("an entry that is put off lets the next one come, and one without readings can still be asked about", () => {
  const id = some.find((x) => endingOf(x)!.last.length > 1)!;
  const { goal, d, end } = to(id);
  const items = today(d, every, [], said({ goal, later: { [end.last[0].id]: now + 1 } }), now, 30);
  assert.ok(items.some((x) => x.kind === "step" && x.step.id === end.last[1].id));
  const lone = to(some.find((x) => !endingOf(x)!.on.length)!);
  assert.ok(scopeOf(lone.d, `goal:${lone.goal}`, said(), []).trees.length);
});

test("a journey has one end for an entry, every step after what it needs, and no tie that others imply", () => {
  const check = (d: NextData, goal: string) => {
    const j = journey(d, none, [], said({ goal }), now)!;
    const down = j.steps.map((_, k) => j.ties.filter((t) => t.from === k).map((t) => t.to));
    const under: Set<number>[] = [];
    down.forEach((l, k) => {
      l.forEach((t) => assert.ok(t < k, goal));
      l.forEach((t) => assert.ok(!l.some((x) => under[x].has(t)), `${goal}: a tie too many`));
      under[k] = new Set(l.flatMap((t) => [t, ...under[t]]));
      assert.equal(j.steps[k].height, l.length ? 1 + Math.max(...l.map((t) => j.steps[t].height)) : 0);
    });
    // Nothing that a reading needs was lost with the ties.
    j.steps.forEach((x, k) => x.of !== undefined && d.readings[x.of].needs.forEach((n) => assert.ok([...under[k]].some((t) => j.steps[t].of === n), goal)));
    assert.equal(j.steps.filter((x) => x.state === "now").length, 1, goal);
    return j.steps.length - new Set(j.ties.map((t) => t.to)).size;
  };
  for (const id of some) assert.equal(check(to(id).d, `atom:${id}`), 1, id);
  for (const goal of aims(real)) check(real, goal);
});
