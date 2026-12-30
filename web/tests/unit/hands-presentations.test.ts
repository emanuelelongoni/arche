import assert from "node:assert/strict";
import test from "node:test";
import { all, clash, count, cycles, dihedral, doublings, even, excess, gap, generated, holds, leastPrime, MODELS, next, quaternion, shadow, size, solutions, sums, trace, undo, value, type Perm, type Step } from "../../components/study/hands/grp-presentations/groups.ts";

/** The number of rows if every gap is filled in turn, or undefined if the table is still open after so many steps. */
function closed(rules: string[], fixed: string[], most = 400) {
  const steps: Step[] = [];
  for (let i = 0; i < most; i++) {
    const c = count(rules, fixed, steps);
    const g = gap(c.table, "abAB");
    if (!g) return { ...c, steps };
    steps.push(g);
  }
}

test("the thirty-four pairs in S4, and the pairs in S3 and in a cyclic group", () => {
  const rules = ["bb", "baBAA"];
  const s4 = solutions(rules, all(4));
  assert.equal(s4.length, 34);
  assert.deepEqual([1, 2, 6].map((k) => s4.filter((s) => s.size === k).length), [1, 9, 24]);
  assert.equal(solutions(rules, all(3)).length, 10);
  assert.equal(solutions(rules, generated([[1, 2, 3, 4, 5, 0]])).length, 2);
  assert.equal(cycles([1, 0, 3, 2]), "(1 2)(3 4)");
});

test("Hamilton's line: the forms are multiplied as in the quaternion group", () => {
  // Left regular pictures: i and j as permutations of the eight forms, by multiplication from the right.
  const forms = [0, 1].flatMap((q) => [0, 1, 2, 3].map((p) => [p, q] as [number, number]));
  const at = (c: "i" | "j" | "k"): Perm => forms.map((f) => forms.findIndex((g) => String(g) === String(next(f, c))));
  const [i, j, k] = [at("i"), at("j"), at("k")];
  const chain = (...p: Perm[]) => forms.map((_, x) => p.reduce((y, q) => q[y], x)).join();
  assert.equal(chain(i, i), chain(j, j));
  assert.equal(chain(i, i), chain(k, k));
  assert.equal(chain(i, i), chain(i, j, k));
  assert.equal(chain(i, i, i, i), forms.map((_, x) => x).join());
  assert.equal(new Set(forms.map(([p, q]) => quaternion(p, q))).size, 8);
  assert.deepEqual(MODELS.map((m) => new Set(forms.map(([p, q]) => m.at(p, q))).size), [1, 4, 8]);
});

test("the tables of cosets close with the right number of rows", () => {
  for (const [n, rows] of [[2, 3], [3, 4], [4, 6], [5, 12]]) {
    const c = closed(["aa", "bbb", "ab".repeat(n)], ["ab"])!;
    assert.equal(c.table.size, rows, `n = ${n}`);
    // Each letter permutes the rows, and the rules close.
    const names = [...c.table.keys()];
    const at = Object.fromEntries(["a", "b"].map((l) => [l, names.map((r) => names.indexOf(c.table.get(r)![l]))]));
    assert.ok(holds("aa", at) && holds("bbb", at) && holds("ab".repeat(n), at));
  }
  assert.equal(closed(["aa", "bbb", "ab".repeat(6)], ["ab"], 60), undefined);
  assert.equal(closed(["aa", "aaa", "b"], [])!.table.size, 1);
  assert.equal(closed(["aa", "bbb", "ab".repeat(3)], [])!.table.size, 12);
});

test("the trace of the commutator, by multiplying the matrices", () => {
  type C = [number, number];
  const mul = ([a, b]: C, [c, d]: C): C => [a * c - b * d, a * d + b * c];
  const add = ([a, b]: C, [c, d]: C): C => [a + c, b + d];
  type M = [C, C, C, C];
  const dot = (p: M, q: M): M => [add(mul(p[0], q[0]), mul(p[1], q[2])), add(mul(p[0], q[1]), mul(p[1], q[3])), add(mul(p[2], q[0]), mul(p[3], q[2])), add(mul(p[2], q[1]), mul(p[3], q[3]))];
  const minus = ([x, y]: C): C => [-x, -y];
  const inv = (p: M): M => [p[3], minus(p[1]), minus(p[2]), p[0]];
  for (let l = 2; l <= 8; l++)
    for (let m = 2; m <= 8; m++)
      for (let n = 2; n <= 8; n++) {
        const [x, y, t] = [2 * Math.cos(Math.PI / l), 2 * Math.cos(Math.PI / m), Math.PI / n];
        const w: C = [-Math.cos(t), -Math.sin(t)];
        const A: M = [[x, 0], [-1, 0], [1, 0], [0, 0]];
        const B: M = [[0, 0], w, [-w[0], w[1]], [y, 0]];
        const c = dot(dot(A, B), dot(inv(A), inv(B)));
        const s = add(c[0], c[3]);
        assert.ok(Math.abs(s[0] - trace(l, m, n)) < 1e-9 && Math.abs(s[1]) < 1e-9);
        assert.equal(Math.sign(Math.round((trace(l, m, n) - 2) * 1e9)) + 0, -Math.sign(excess(l, m, n)) + 0);
      }
  assert.deepEqual([2, 3, 4, 5].map((n) => size(2, 3, n)), [6, 12, 24, 60]);
  assert.deepEqual([size(2, 2, 7), size(3, 3, 2), size(2, 3, 6)], [14, 12, Infinity]);
});

test("shadows", () => {
  assert.deepEqual(sums("ababAAA"), [-1, 2]);
  assert.equal(shadow("ababAAA", "aaaBBBB"), 2);
  assert.equal(shadow("ababAAA", "aaaBBBBB"), 1);
  assert.equal(shadow("aabb", "ab"), Infinity);
});

test("the three lists with one rule, seen by small groups", () => {
  const lists = [["abaBAB"], ["aaBBB"], ["aaBBBBB"]];
  const onto = (g: Perm[]) => lists.map((r) => solutions(r, g).filter((s) => s.size === g.length).length);
  assert.deepEqual(onto(dihedral(3)), [6, 6, 0]);
  assert.deepEqual(onto(dihedral(5)), [0, 0, 20]);
  for (const g of [all(4), even(4), even(5)]) assert.equal(onto(g)[0], onto(g)[1]);
});

test("the false street breaks exactly one rule", () => {
  for (let m = 1; m <= 9; m++) for (let k = 1; k <= 9; k++) assert.equal(clash(k, m).length > 0, k === m);
});

test("the powers of two come back after more than one and fewer than p steps", () => {
  for (const p of [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]) {
    const d = doublings(p).length;
    assert.ok(d > 1 && d < p && leastPrime(d) < p && 2 ** Math.min(d, 1) !== 1);
  }
  assert.equal(value("abAB", { a: [1, 0, 2], b: [0, 2, 1] }).join(), undo(value("baBA", { a: [1, 0, 2], b: [0, 2, 1] })).join());
});
