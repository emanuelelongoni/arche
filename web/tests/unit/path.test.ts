import assert from "node:assert/strict";
import path from "node:path";
import { test } from "node:test";
import { courses, placed } from "../../lib/placed.ts";
import { readPlan } from "../../lib/plan.ts";
import type { Logged } from "../../lib/study/drilled.ts";
import { believe, type Belief } from "../../lib/study/known.ts";
import { choose, type NextData, type NextReading, type Said } from "../../lib/study/next.ts";
import { aims, offer, pathOf, suggest } from "../../lib/study/path.ts";
import { below, legs, WAYS } from "../../lib/study/way.ts";

const root = path.join(import.meta.dirname, "..", "..", "..");
const plan = readPlan(root);
const all = placed(root, plan);
const { backgrounds, paths } = courses(root, all);
const trees = [...new Set(all.map((r) => r.tree))];
/** The real plan, without its texts as HTML. */
const d: NextData = {
  subjects: trees.map((id) => ({ id, title: id })),
  readings: all.map((r) => ({
    id: r.id,
    slug: r.id,
    href: `/read/${r.id}`,
    written: true,
    title: r.reading.question,
    plain: r.reading.question,
    inquiry: r.inquiry.id,
    role: r.reading.role,
    needs: r.needs,
    because: r.needs.map((j) => r.reading.needs[all[j].id] ?? ""),
    helps: all.flatMap((x, j) => (x.id in r.reading.helps ? [j] : [])),
    able: r.reading.able[0],
    tree: trees.indexOf(r.tree),
    opens: 0,
    minutes: 30,
    recall: false,
    questions: r.questions.map((q) => ({ id: (q.drill ?? q.check)!, guess: 0.2, needs: [] })),
    at: [0, 0],
  })) as NextReading[],
  further: [],
  inquiries: [...new Set(all.map((r) => r.inquiry))].map((q) => ({ id: q.id, title: q.title ?? q.question, question: q.question, answer: q.answer ?? "" })),
  ideas: paths,
  grounds: Object.keys(backgrounds).map((id) => ({ id, title: backgrounds[id] })),
  owner: Object.fromEntries(all.flatMap((r, i) => r.questions.flatMap((q) => (q.drill ? [[q.drill, i]] : [])))),
  devs: Object.fromEntries(all.flatMap((r, i) => (r.reading.exists ? [[r.reading.exists, i]] : []))),
  background: [],
};
const now = 1.75e12;
const said = (more: Partial<Said> = {}): Said => ({ v: 1, from: null, far: {}, focus: [], scope: null, lacks: [], began: null, ended: null, says: {}, later: {}, goal: null, way: null, grounds: [], set: {}, ...more });
/** A belief that is certain: these, and nothing else. */
const sure = (has: (i: number) => boolean): Belief => ({ ...believe(d.readings, d.subjects.map(() => 0), [], 20), held: d.readings.map((_, i) => (has(i) ? 1 : 0)) });
const at = (id: string) => d.readings.findIndex((r) => r.id === id);

test("on every way to every aim each reading comes after what it needs, and only once", () => {
  for (const g of aims(d))
    for (const way of WAYS) {
      const walk = [...new Set(legs(d, g, way).flatMap((l) => l.read))];
      assert.ok(walk.length, g);
      walk.forEach((i, k) => d.readings[i].needs.forEach((j) => assert.ok(walk.indexOf(j) >= 0 && walk.indexOf(j) < k, `${g}, ${way}: ${d.readings[i].id} before ${d.readings[j].id}`)));
    }
});

test("no station of an idea was read on the way to an earlier one", () => {
  for (const x of paths) {
    const met = new Set<number>();
    for (const s of x.stations) {
      for (const i of s.read) assert.ok(!met.has(i), `${x.id}: ${d.readings[i].id}`);
      below(d, s.read).forEach((i) => met.add(i));
    }
  }
});

test("whatever one has, a path has at most nine stations, each with a reason, and one of them is where one is", () => {
  const minds = [() => false, (i: number) => i % 3 === 0, (i: number) => d.readings[i].needs.length < 2, (i: number) => d.readings[i].tree === 0];
  for (const has of minds)
    for (const g of aims(d))
      for (const way of WAYS) {
        const b = sure(has);
        const p = pathOf(d, b, [], said({ goal: g, way }), now)!;
        assert.ok(p.stations.length >= 1 && p.stations.length <= 9, `${g}: ${p.stations.length}`);
        assert.ok(p.stations.every((x) => x.why && x.title && x.href), g);
        assert.equal(new Set(p.stations.map((x) => x.title)).size, p.stations.length, `${g}, ${way}: ${p.stations.map((x) => x.title)}`);
        if (p.reached) continue;
        assert.equal(p.stations.filter((x) => x.state === "now").length, 1, g);
        // What the page proposes to read now is where the path says one is.
        const [first] = choose(d, b, [], said({ goal: g, way }), now);
        assert.ok(p.stations.find((x) => x.state === "now")!.read.some((r) => r.of === first), g);
        // Everything lacking is in front, and nothing is lost when stations are joined.
        const ahead = new Set(p.stations.filter((x) => x.state !== "behind").flatMap((x) => x.read.map((r) => r.of)));
        for (const i of legs(d, g, way).flatMap((l) => l.read)) assert.ok(has(i) || ahead.has(i), `${g}: ${d.readings[i].id}`);
      }
});

test("a path goes on after a reading, also if not all went well, and it ends", () => {
  const goal = "idea:again";
  const walk = [...new Set(legs(d, goal, "straight").flatMap((l) => l.read))];
  const first = d.readings[walk[0]];
  const read: Logged[] = [{ drill: all[walk[0]].reading.exists! + ".check-1", at: now, result: "helped" } as Logged];
  const half = { ...sure(() => false), held: d.readings.map((_, i) => (i === walk[0] ? 0.5 : 0)) };
  const next = (log: Logged[]) => pathOf(d, half, log, said({ goal }), now)!.stations.flatMap((x) => x.read).find((r) => !r.has)!.of;
  assert.equal(next([]), walk[0], first.id);
  assert.notEqual(next(read), walk[0]);
  const end = pathOf(d, sure(() => true), [], said({ goal }), now)!;
  assert.ok(end.reached && end.stations.every((x) => x.state === "behind") && end.minutes === 0);
});

test("what one puts off is passed over, and an aim that is no longer there does no harm", () => {
  const [first, second] = [...new Set(legs(d, "sylow", "straight").flatMap((l) => l.read))];
  const b = sure(() => false);
  assert.equal(choose(d, b, [], said({ goal: "sylow" }), now)[0], first);
  assert.notEqual(choose(d, b, [], said({ goal: "sylow", later: { [d.readings[first].id]: now + 1 } }), now)[0], first);
  assert.ok(second !== undefined);
  assert.equal(pathOf(d, b, [], said({ goal: "gone" }), now), null);
  assert.equal(pathOf(d, b, [], said({ goal: "idea:gone" }), now), null);
  assert.ok(choose(d, b, [], said({ goal: "gone" }), now).length);
});

test("four different aims are proposed, and what one knows from elsewhere counts", () => {
  const b = sure((i) => d.readings[i].needs.length === 0);
  const list = suggest(d, b, [], said({ grounds: ["philosophy"] }));
  assert.equal(new Set(list.map((o) => o.id)).size, 4);
  const ideas = list.filter((o) => o.id.startsWith("idea:"));
  assert.ok(ideas.length === 2 && ideas.every((o) => o.because));
  assert.equal(offer(d, b, [], said(), "read:" + d.readings[at("sylow/existence")].id)!.trees.length, 1);
});

test("where a question has no answer in the plan yet, its station still says why it is there", () => {
  const bare = { ...d, inquiries: d.inquiries.map((q) => ({ ...q, answer: "" })), readings: d.readings.map((r) => ({ ...r, because: r.because.map(() => "") })) };
  for (const g of aims(bare)) for (const x of pathOf(bare, sure(() => false), [], said({ goal: g }), now)!.stations) assert.ok(x.why, `${g}: ${x.title}`);
});

test("somebody who has begun nothing and names no subject begins where nothing else would have helped", () => {
  const nothing = believe(d.readings, d.subjects.map(() => 0), []);
  // Also after questions in one subject after the other, all answered with "Not sure".
  for (const k of [-1, ...d.subjects.keys()]) {
    const asked = d.readings.flatMap((r, i) => (r.tree === k && !r.needs.length ? [{ of: i, answer: "unsure" as const, guess: 0.2 }] : []));
    const first = d.readings[choose(d, believe(d.readings, d.subjects.map(() => 0), asked), [], said({}), now)[0]];
    assert.deepEqual([first.needs, first.helps], [[], []], `${d.subjects[k]?.id}: ${first.id}`);
  }
  // A subject they name is theirs to begin, whatever would help.
  const [rings] = choose(d, nothing, [], said({ focus: ["rings"] }), now);
  assert.equal(d.subjects[d.readings[rings].tree].id, "rings");
});
