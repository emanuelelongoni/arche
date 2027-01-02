import { test } from "node:test";
import assert from "node:assert/strict";
import { act, affine, clever, com, contains, cyc, divisors, fano, generate, hunt, inTheWay, inside, lacking, maximal, meet, mul, normaliser, one, plan, returns, rounds, same, show, stabiliser, subgroups, upToConjugation, type Perm, type Square } from "../../components/study/hands/grp-solvable/perm.ts";

const S4 = generate(4, [cyc(4, [1, 2]), cyc(4, [1, 2, 3, 4])]);
const all = <T,>(list: T[]): T[][] => (list.length < 2 ? [list] : list.flatMap((a, i) => all([...list.slice(0, i), ...list.slice(i + 1)]).map((r) => [a, ...r])));

test("all six elements of S3 in every order give the three exchanges, 240 times each", () => {
  const count: Record<string, number> = {};
  for (const o of all(generate(3, [cyc(3, [1, 2]), cyc(3, [1, 2, 3])]).all)) {
    const r = show(o.reduce(mul));
    count[r] = (count[r] ?? 0) + 1;
  }
  assert.deepEqual(count, { "(1 2)": 240, "(1 3)": 240, "(2 3)": 240 });
});

test("the quaternions of the tool multiply as they should", () => {
  const [i, j]: Perm[] = [[1, 4, 3, 6, 5, 0, 7, 2], [2, 7, 4, 1, 6, 3, 0, 5]];
  assert.equal(generate(8, [i, j]).all.length, 8);
  assert.equal(mul(i, j)[0], 3);
  assert.equal(mul(j, i)[0], 7);
  assert.equal(mul(i, i)[0], 4);
  assert.equal(mul(j, j)[0], 4);
});

test("four books are back after three rounds, and five can be kept away", () => {
  const list = S4.all;
  const first = new Map(list.flatMap((a) => list.map((b) => com(a, b))).map((c) => [show(c), c]));
  const second = new Map([...first.values()].flatMap((a) => [...first.values()].map((b) => com(a, b))).map((c) => [show(c), c]));
  for (const a of second.values()) for (const b of second.values()) assert.equal(show(com(a, b)), "e");
  assert.ok(second.size > 1);
  for (const k of [1, 2, 3, 4]) assert.equal(show(rounds(clever(k, [1, 2, 3])).at(-1)![0]), "(1 2 3)");
});

test("the tour moves the books only if all four switches are on", () => {
  const list = plan(2, 1, [1, 2, 3]);
  assert.equal(list.length, 16);
  for (let s = 0; s < 16; s++) {
    const r = list.filter((v) => (s >> (v.room - 1)) & 1).reduce<Perm>((p, v) => mul(p, v.turn), one(5));
    assert.equal(show(r), s === 15 ? "(1 2 3)" : "e");
  }
  assert.deepEqual(list.toReversed().slice(0, 5).map((v) => `${v.room}${show(v.turn)}`), ["3(1 2 3)", "4(1 4 5)", "3(1 3 2)", "4(1 5 4)", "1(1 3 2)"]);
});

test("subgroups, maximal ones and missing divisors", () => {
  const list = subgroups(S4);
  assert.equal(list.length, 30);
  assert.equal(upToConjugation(S4, list).length, 11);
  assert.deepEqual(maximal(S4, list).map((h) => h.all.length), [6, 6, 6, 6, 8, 8, 8, 12]);
  assert.deepEqual(list.filter((h) => lacking(h, list).length).map((h) => [h.all.length, lacking(h, list)]), [[12, [6]]]);
  for (const [g, n] of [[affine(5, [2]), 14], [affine(6, [5]), 16]] as const) assert.equal(subgroups(g).length, n);
  const f = affine(7, [3]);
  assert.deepEqual(upToConjugation(f, maximal(f, subgroups(f))).map((v) => [v.h.all.length, v.count]), [[6, 7], [14, 1], [21, 1]]);
});

test("two of three complements in the simple group with 168 elements", () => {
  const g = fano();
  assert.equal(g.all.length, 168);
  assert.equal(generate(7, g.all).all.length, 168);
  const seven = g.all.find((a) => a.every((v, i) => v !== i))!;
  const b = normaliser(g, generate(7, [seven]));
  assert.equal(b.all.length, 21);
  for (const x of one(7)) assert.equal(meet(stabiliser(g, x), b).all.length, 3);
});

test("only the multiples of 60 and of 168 are in the way", () => {
  const bad = one(1000).map((i) => i + 1).filter((n) => inTheWay(n).length);
  assert.equal(bad.length, 20);
  assert.ok(bad.every((n) => n % 60 === 0 || n % 168 === 0));
});

test("a direction is found whenever the map returns after p − 1 steps", () => {
  for (const p of [2, 3, 5]) for (const a of one(p)) for (const b of one(p)) for (const c of one(p)) for (const d of one(p)) {
    const m: Square = [a, b, c, d];
    if (!returns(m, p)) continue;
    for (const v of [[1, 0], [0, 1], [1, 1]]) {
      const steps = hunt(m, v, p);
      assert.ok(!steps.at(-1)!.some(Boolean));
      const w = steps.at(-2)!;
      assert.deepEqual(act(m, w, p), w.map((x) => (x * (steps.length - 1)) % p));
    }
  }
  assert.ok(returns([0, 4, 1, 0], 5) && returns([3, 1, 1, 3], 7) && !returns([0, 1, 1, 1], 2));
  assert.ok(contains(S4, one(4)) && inside(generate(4, []), S4) && same(one(3), one(3)) && divisors(12).length === 6);
});
