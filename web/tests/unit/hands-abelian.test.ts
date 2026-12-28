import assert from "node:assert/strict";
import test from "node:test";
import { exponent, inverse, lcm, meeting, order, power, trade, units } from "../../components/study/hands/grp-abelian/abelian.ts";
import * as carry from "../../components/study/hands/grp-abelian/carry.ts";
import { left, pairs, same } from "../../components/study/hands/grp-abelian/last-boxes.ts";
import { columnsOf, contains, order as sizeOf, pair, partner, right, rows, subgroups, type Sub } from "../../components/study/hands/grp-abelian/partner.ts";
import { box, det, inside, standard, type Point } from "../../components/study/hands/grp-abelian/plane.ts";
import { automorphisms, chance, tally, typeOf } from "../../components/study/hands/grp-abelian/random.ts";
import { steps, type Matrix } from "../../components/study/hands/grp-abelian/smith.ts";
import { TABLES, friends, move } from "../../components/study/hands/grp-abelian/table.ts";
import { columns, difference, fits, invariant, solutions } from "../../components/study/hands/grp-abelian/types.ts";

const near = (x: number, y: number, e = 1e-12) => assert.ok(Math.abs(x - y) <= e, `${x} is not near ${y}`);
const lists = (moduli: number[]) => moduli.reduce<number[][]>((all, m) => all.flatMap((v) => Array.from({ length: m }, (_, x) => [...v, x])), [[]]);

test("modulo n the trade of two units has the least common multiple as its order", () => {
  for (const n of [5, 16, 24, 40, 91]) {
    const all = units(n);
    assert.equal(Math.max(...all.map((a) => order(a, n))), exponent(n));
    for (const a of all) {
      assert.equal((a * inverse(a, n)) % n, 1);
      for (const b of all) {
        const { k, l } = trade(order(a, n), order(b, n));
        assert.equal(order((power(a, k, n) * power(b, l, n)) % n, n), lcm(order(a, n), order(b, n)));
      }
    }
  }
  assert.equal(exponent(1000), 100);
});

test("for u of the largest order the equation for w can be solved, and x / w is a good partner", () => {
  for (const n of [15, 16, 40, 60]) {
    const u = units(n).find((a) => order(a, n) === exponent(n))!;
    for (const x of units(n)) {
      const { d, roots } = meeting(u, x, n);
      assert.ok(roots.length > 0);
      for (const w of roots) {
        const y = (x * inverse(w, n)) % n;
        assert.equal(order(y, n), d);
        assert.equal(meeting(u, y, n).at, 1);
      }
    }
  }
});

test("solutions are counted as in a list of all elements, and decide", () => {
  const groups = [[8, 2], [4, 4], [4, 2, 2], [16], [2, 8], [6, 4], [12, 2], [24], [3, 8]];
  for (const g of groups) {
    const all = lists(g);
    for (let n = 1; n <= 24; n++) assert.equal(solutions(g, n), all.filter((v) => v.every((x, i) => (x * n) % g[i] === 0)).length);
    invariant(g).reduce((a, b) => (assert.equal(b % a, 0), b), 1);
    assert.equal(difference(g, invariant(g)), null);
  }
  assert.equal(difference([8, 2], [2, 8]), null);
  assert.equal(difference([4, 4], [4, 2, 2]), 2);
  assert.equal(difference([6, 4], [12, 2]), null);
  assert.deepEqual(columns([3, 2]), [2, 2, 1]);
  assert.ok(fits([2, 1], [3, 1]));
  assert.ok(!fits([1, 1, 1], [3, 3]));
});

test("an automorphism is found exactly if one of all automorphisms does it", () => {
  // All 64-element-by-element: images of the three generators that respect the orders and reach everything.
  const { MODULI, code, generated, triple } = carry;
  const order = (g: number) => [1, 2, 4, 8].find((k) => carry.times(k, g) === 0)!;
  const all = lists([...MODULI]).map((v) => code(v as carry.Triple));
  const maps: number[][] = [];
  for (const a of all.filter((g) => order(g) === 8))
    for (const b of all.filter((g) => order(g) <= 4))
      for (const c of all.filter((g) => order(g) <= 2)) if (generated([a, b, c]).size === 64) maps.push([a, b, c]);
  assert.equal(maps.length, automorphisms([3, 2, 1], 2));
  const image = (m: number[], g: number) => triple(g).reduce((s, k, i) => carry.sum(s, carry.times(k, m[i])), 0);
  const key = (h: Set<number>) => [...h].sort((x, y) => x - y).join();
  const samples = [[code([2, 1, 0])], [code([2, 0, 1])], [code([4, 0, 0])], [code([0, 2, 0])], [code([0, 0, 1])], [code([2, 0, 0]), code([0, 0, 1])], [code([0, 1, 0]), code([4, 0, 0])]];
  for (const g of samples) {
    const h = generated(g);
    const orbit = new Set(maps.map((m) => key(generated(g.map((x) => image(m, x))))));
    for (const k of samples.map(generated)) {
      const found = carry.carry(g, h, k);
      assert.equal(found !== null, orbit.has(key(k)));
      if (found) assert.equal(key(generated(g.map((x) => image(found, x)))), key(k));
    }
  }
});

test("a lattice in the plane has as many points in its box as its determinant says", () => {
  const R = [-5, -2, 0, 1, 3, 4];
  for (const [a, b, c, d] of lists([6, 6, 6, 6]).map((v) => v.map((i) => R[i]))) {
    const [v, w]: Point[] = [[a, b], [c, d]];
    if (!det(v, w)) continue;
    assert.equal(box(v, w).length, Math.abs(det(v, w)));
    const s = standard(v, w);
    assert.equal(s.e * s.d, Math.abs(det(v, w)));
    assert.ok(0 <= s.a && s.a < s.e && inside(v, w, [s.e, 0]) && inside(v, w, [s.a, s.d]));
  }
});

test("steps without division reach a diagonal in which each entry divides the next", () => {
  const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : Math.abs(a));
  for (const v of lists([5, 5, 5, 5]).map((x) => x.map((i) => [-6, -3, 0, 4, 10][i]))) {
    const m: Matrix = [v.slice(0, 2), v.slice(2)];
    const [[p, x], [y, q]] = steps(m).at(-1)!.m;
    assert.deepEqual([Math.abs(x), Math.abs(y)], [0, 0]);
    assert.equal(Math.abs(p), v.reduce(gcd, 0));
    assert.equal(Math.abs(p * q), Math.abs(v[0] * v[3] - v[1] * v[2]));
  }
});

test("a move of the friends keeps the total, and can be taken back", () => {
  for (const { lines } of TABLES)
    for (let i = 0; i < 4; i++) {
      const at = [4, 0, -1, 2];
      const next = move(at, lines, i, 1);
      assert.equal(next.reduce((a, b) => a + b), 5);
      assert.equal(at[i] - next[i], friends(lines, i).length);
      assert.deepEqual(move(next, lines, i, -1), at);
    }
});

test("turning over exchanges subgroup and quotient and reverses inclusions", () => {
  const key = ({ e, d, a }: Sub) => `${e},${d},${a}`;
  for (const [m, n] of [[1, 1], [4, 4], [8, 2], [4, 2], [6, 9], [8, 8]]) {
    const all = subgroups(m, n);
    const keys = new Set(all.map(key));
    for (const h of all) {
      const o = partner(m, n, h);
      assert.ok(keys.has(key(o)));
      assert.equal(key(partner(m, n, o)), key(h));
      assert.equal(sizeOf(m, n, h) * sizeOf(m, n, o), m * n);
      assert.deepEqual(pair(right(m, n, h)), pair(columnsOf(o)));
      for (const g of all) assert.equal(contains(g, h), contains(o, partner(m, n, g)));
    }
    assert.equal(rows(m, n).rows.flat().length, all.length);
  }
  assert.deepEqual(rows(4, 4).rows.map((r) => r.length), [1, 3, 7, 3, 1]);
});

test("automorphisms and probabilities agree with complete lists", () => {
  assert.deepEqual([[], [1], [2], [1, 1], [3], [2, 1], [1, 1, 1]].map((t) => automorphisms(t, 2)), [1, 1, 2, 6, 4, 8, 168]);
  // The images of the generators, wherever they generate everything.
  for (const [t, p] of [[[2, 1], 2], [[2, 2], 2], [[3, 1], 2], [[1, 1], 3], [[2, 1], 3]] as [number[], number][]) {
    const moduli = t.map((e) => p ** e);
    const all = lists(moduli);
    const choices = moduli.map((o) => all.filter((v) => v.every((x, i) => (x * o) % moduli[i] === 0)));
    const reach = (a: number[], b: number[]) => new Set(all.map(([x, y]) => moduli.map((m, i) => (x * a[i] + y * b[i]) % m).join())).size;
    assert.equal(choices[0].flatMap((a) => choices[1].filter((b) => reach(a, b) === all.length)).length, automorphisms(t, p));
  }
  const count = new Map<string, number>();
  for (const [a, b, c, d] of lists([8, 8, 8, 8])) {
    const t = String(typeOf([[a, b], [c, d]], 2, 3));
    count.set(t, (count.get(t) ?? 0) + 1);
  }
  for (const t of [[], [1], [2], [1, 1], [2, 1], [2, 2]]) near(count.get(String(t))! / 4096, chance(t, 2, 2));
  assert.equal(chance([1, 1, 1], 2, 2), 0);
  assert.equal(tally(3, 3, 50).reduce((a, b) => a + b), 50);
});

test("cutting boxes counts all subgroups killed by p, by their quotient", () => {
  for (const [shape, p] of [[[3, 2, 1], 2], [[2, 2, 1], 2], [[2, 1, 1], 3]] as [number[], number][]) {
    const moduli = shape.map((e) => p ** e);
    const all = lists(moduli);
    const add = (v: number[], w: number[]) => v.map((x, i) => (x + w[i]) % moduli[i]);
    const killed = all.filter((v) => v.every((x, i) => (x * p) % moduli[i] === 0));
    const found = new Map<string, number[][]>([["0,0,0", [[0, 0, 0]]]]);
    for (const h of found.values())
      for (const x of killed) {
        if (h.some((y) => String(y) === String(x))) continue;
        const next = Array.from({ length: p }, (_, k) => h.map((y) => Array.from({ length: k }).reduce<number[]>((s) => add(s, x), y))).flat();
        found.set(next.map(String).sort().join(" "), next);
      }
    // The type of a quotient, as the numbers of its elements killed by p, p², p³.
    const seen = new Map<string, number>();
    for (const h of new Map([...found.values()].map((x) => [x.map(String).sort().join(" "), x])).values()) {
      const members = new Set(h.map(String));
      const t = `${h.length}|${[p, p * p, p ** 3].map((n) => all.filter((v) => members.has(String(v.map((x, i) => (x * n) % moduli[i])))).length / h.length)}`;
      seen.set(t, (seen.get(t) ?? 0) + 1);
    }
    const told = new Map<string, number>();
    for (const bits of lists([2, 2, 2])) {
      const cut = bits.flatMap((b, i) => (b ? [i] : []));
      const t = `${p ** cut.length}|${[1, 2, 3].map((k) => p ** left(shape, cut).reduce((s, r) => s + Math.min(r, k), 0))}`;
      told.set(t, (told.get(t) ?? 0) + p ** pairs(cut).length);
    }
    assert.deepEqual([...seen].sort(), [...told].sort());
  }
  assert.deepEqual(same([4, 2, 2], [0, 2]), [0, 1]);
});
