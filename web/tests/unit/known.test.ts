import assert from "node:assert/strict";
import path from "node:path";
import { test } from "node:test";
import { placed } from "../../lib/placed.ts";
import { readPlan } from "../../lib/plan.ts";
import { DAY, MOST, ask, believe, comeBack, doubt, gains, opens, proposals, type Evidence, type Node } from "../../lib/study/known.ts";

const root = path.join(import.meta.dirname, "..", "..", "..");
const real = placed(root, readPlan(root));
const nodes: Node[] = real.map(({ id, needs }) => ({ id, needs }));
const at = (id: string) => nodes.findIndex((n) => n.id === id);
const guess = nodes.map(() => 0.2);
const ones = nodes.map(() => 1);

/** The same model, worked out by going through every set: possible for a few readings only. */
function exactly(few: Node[], from: number, evidence: Evidence[]) {
  const deep: number[] = [];
  few.forEach((n, i) => (deep[i] = n.needs.length ? 1 + Math.max(...n.needs.map((j) => deep[j])) : 0));
  const top = Math.max(1, ...deep);
  const held = few.map(() => 0);
  const edge = few.map(() => 0);
  let all = 0;
  for (let t = 0; t <= 10; t++)
    for (let m = 0; m < 2 ** few.length; m++) {
      const has = (i: number) => (m >> i) & 1;
      let p = from ? Math.exp(-(((t / 10 - from) / 0.35) ** 2) / 2) + 0.05 : t ? 0.15 * Math.exp(-0.4 * t) + 0.01 : 1;
      few.forEach((n, i) => {
        const c = (t ? Math.min(0.96, Math.max(0.04, 1 / (1 + Math.exp(-7 * ((t / 10) * 1.3 - 0.15 - deep[i] / top))))) : 0.04) * (n.needs.every(has) ? 1 : 0.05);
        p *= has(i) ? c : 1 - c;
      });
      for (const e of evidence) p *= has(e.of) ? { right: 0.88, wrong: 0.08, unsure: 0.04 }[e.answer] : e.answer === "right" ? e.guess : (1 - e.guess) / 2;
      all += p;
      few.forEach((n, i) => {
        if (has(i)) held[i] += p;
        else if (n.needs.every(has)) edge[i] += p;
      });
    }
  return { held: held.map((x) => x / all), edge: edge.map((x) => x / all) };
}

test("the sets that are drawn agree with going through all of them", () => {
  const few: Node[] = [[], [0], [0], [1, 2], [2], [3, 4], [5]].map((needs, i) => ({ id: String(i), needs }));
  const cases: Evidence[][] = [
    [],
    [{ of: 3, answer: "right", guess: 0.2 }],
    [{ of: 5, answer: "right", guess: 0.2 }, { of: 1, answer: "unsure", guess: 0.2 }],
    [{ of: 2, answer: "wrong", guess: 0.2 }, { of: 4, answer: "right", guess: 0.2 }, { of: 6, answer: "wrong", guess: 0.2 }],
  ];
  for (const [from, evidence] of [0, 0.5].flatMap((f) => cases.map((e) => [f, e] as const))) {
    const truth = exactly(few, from, evidence);
    const b = believe(few, from, evidence, 20000);
    few.forEach((_, i) => {
      assert.ok(Math.abs(b.held[i] - truth.held[i]) < 0.03, `held ${i}: ${b.held[i]} and ${truth.held[i]}`);
      assert.ok(Math.abs(b.edge[i] - truth.edge[i]) < 0.03, `edge ${i}: ${b.edge[i]} and ${truth.edge[i]}`);
    });
  }
});

test("a right answer speaks for what lies below, and a wrong one against what lies above", () => {
  const none = believe(nodes, 0.5, []);
  const k = at("homs/kernels");
  const up = believe(nodes, 0.5, [{ of: k, answer: "right", guess: 0.2 }]);
  const down = believe(nodes, 0.5, [{ of: k, answer: "unsure", guess: 0.2 }]);
  const below = at("quotient-group/cosets-form-a-group");
  const above = at("homs/diamond");
  assert.ok(up.held[below] > none.held[below] + 0.1);
  assert.ok(down.held[above] < none.held[above] - 0.05);
});

// All readings with their subjects, as the page has them.
const names = [...new Set(real.map((r) => r.tree))];
const whole: Node[] = real.map((r) => ({ id: r.id, needs: r.needs, tree: names.indexOf(r.tree) }));

test("whoever has begun nothing is not thought to have the first readings", () => {
  const b = believe(whole, names.map(() => 0), []);
  whole.forEach((n, i) => assert.ok(b.held[i] < 0.35, `${n.id}: ${b.held[i]}`));
  // But one good answer is believed more than that.
  const first = whole.findIndex((n) => !n.needs.length);
  assert.ok(believe(whole, names.map(() => 0), [{ of: first, answer: "right", guess: 0.12, hard: 2 }]).held[first] > 0.6);
});

test("the belief does not hang on the luck of the draw, with all readings and in each subject", () => {
  // Somebody who says they have come far and is sure of nothing; and one who has the lower part of every subject.
  const deep: number[] = [];
  whole.forEach((n, i) => (deep[i] = Math.max(0, ...n.needs.map((j) => deep[j] + 1))));
  const asked = whole.flatMap((_, i) => (i % 22 === 3 ? [i] : []));
  const cases: [(number | null)[], Evidence[]][] = [
    [names.map((_, k) => (k < 3 ? 1 : 0)), asked.map((of) => ({ of, answer: "unsure", guess: 0.12, hard: 2 }))],
    [names.map(() => 0.67), asked.map((of) => ({ of, answer: deep[of] < 4 ? "right" : "wrong", guess: 0.12, hard: 2 }))],
  ];
  for (const [far, evidence] of cases) {
    const [first, ...others] = [1, 2, 3, 4].map((seed) => believe(whole, far, evidence, undefined, seed).held);
    for (const held of others) {
      const off = held.map((p, i) => Math.abs(p - first[i]));
      assert.ok(Math.max(...off) < 0.2, `off by ${Math.max(...off)}`);
      assert.ok(off.filter((x) => x > 0.1).length <= 5, `${off.filter((x) => x > 0.1).length} readings are off by more than 0.1`);
    }
  }
});

test("the same answers give the same belief", () => {
  const e: Evidence[] = [{ of: 7, answer: "right", guess: 0.2 }];
  assert.deepEqual(believe(nodes, 0.3, e).held, believe(nodes, 0.3, e).held);
});

test("a question about what is certain gains nothing, and the best one gains something", () => {
  const b = believe(nodes, 0.5, []);
  const g = gains(b, guess);
  assert.ok(Math.max(...g) > 0.3);
  assert.ok(Math.min(...g) > -1e-9);
  assert.ok(doubt(b) > Math.max(...g));
});

test("somebody who knows nothing is sent to a first reading, and is asked little", () => {
  const left = nodes.map((_, i) => real[i].questions.length);
  const evidence: Evidence[] = [];
  let b = believe(nodes, 0, evidence);
  for (let i = ask(b, left.map((l) => l > 0), guess, 0); i !== null; i = ask(b, left.map((l) => l > 0), guess, evidence.length)) {
    left[i]--;
    evidence.push({ of: i, answer: "unsure", guess: 0.2 });
    b = believe(nodes, 0, evidence);
  }
  assert.ok(evidence.length <= MOST);
  const [first] = proposals(b, { worth: ones });
  assert.equal(nodes[first].needs.length, 0, nodes[first].id);
});

test("somebody who has everything is proposed nothing they have", () => {
  const b = believe(nodes, 1, nodes.map((_, of) => ({ of, answer: "right", guess: 0.1 })));
  assert.deepEqual(proposals(b, { worth: ones }), []);
});

test("what was learned here says nothing about what was there before", () => {
  const mean = (l: number[]) => l.reduce((a, x) => a + x, 0) / l.length;
  // The first dozen readings of the first subject, read here and answered well, from somebody who had not begun.
  const first = real.flatMap((r, i) => (r.tree === real[0].tree ? [i] : []));
  const read = first.slice(0, 12);
  const rest = first.slice(12);
  const say = (after: boolean) => believe(real.map((r) => ({ id: r.id, needs: r.needs, tree: r.tree === real[0].tree ? 0 : 1 })), [0, 0], read.map((of) => ({ of, answer: "right", guess: 0.2, ...(after ? { after } : {}) })));
  const [before, here, nothing] = [say(false), say(true), believe(real.map((r) => ({ id: r.id, needs: r.needs, tree: r.tree === real[0].tree ? 0 : 1 })), [0, 0], [])];
  const held = (b: typeof here, of: number[]) => mean(of.map((i) => b.held[i]));
  assert.ok(held(here, read) > 0.85);
  assert.ok(held(before, rest) > held(nothing, rest) + 0.05);
  assert.ok(held(here, rest) < held(nothing, rest) + 0.03);
  // What stands on them is now within reach.
  assert.ok(mean(rest.filter((i) => real[i].needs.every((j) => read.includes(j))).map((i) => here.edge[i])) > 0.6);
});

test("what is set aside is not proposed", () => {
  const b = believe(nodes, 0.3, []);
  const [first] = proposals(b, { worth: ones });
  assert.ok(!proposals(b, { worth: ones, not: new Set([first]) }).includes(first));
});

test("the plan gives an order in which every need comes first", () => {
  nodes.forEach((n, i) => n.needs.forEach((j) => assert.ok(j < i)));
  assert.equal(opens(nodes)[0], nodes.filter((n, i) => i && below(i).has(0)).length);
  function below(i: number): Set<number> {
    return new Set(nodes[i].needs.flatMap((j) => [j, ...below(j)]));
  }
});

test("coming back: later after each good day, tomorrow after a miss", () => {
  const d = (n: number) => n * DAY;
  assert.equal(comeBack([]), null);
  assert.equal(comeBack([{ answer: "right", at: 0 }]), d(3));
  assert.equal(comeBack([{ answer: "right", at: 0 }, { answer: "right", at: 1000 }]), 1000 + d(3));
  assert.equal(comeBack([{ answer: "right", at: 0 }, { answer: "right", at: d(3) }]), d(13));
  assert.equal(comeBack([{ answer: "right", at: 0 }, { answer: "wrong", at: d(3) }]), d(4));
});
