import assert from "node:assert/strict";
import test from "node:test";
import { exchanges, isEven, shapes, unnoticed } from "../../components/study/hands/grp-renaming/circles.ts";
import { COLUMNS, note } from "../../components/study/hands/grp-renaming/days.ts";
import { left } from "../../components/study/hands/grp-renaming/pairs.ts";
import { commutator, conj, cycles, id, inv, mul, odd, perm, same, show, type Perm } from "../../components/study/hands/grp-renaming/perm.ts";
import { touch, values, type Term } from "../../components/study/hands/grp-renaming/values.ts";

const orders = (l: number[]): number[][] => (l.length ? l.flatMap((a) => orders(l.filter((b) => b !== a)).map((r) => [a, ...r])) : [[]]);
const S = (n: number): Perm[] => orders(id(n));
const moved = (p: Perm) => p.filter((v, i) => v !== i).length;

test("a commutator with a circle of three moves at most six points, and two of them make a circle of three", () => {
  const x = perm(8, [0, 1], [2, 3], [4, 5], [6, 7]);
  const w = commutator(perm(8, [0, 1, 2]), x);
  assert.equal(show(w), "(1 3)(2 4)");
  assert.equal(show(commutator(perm(8, [0, 2, 4]), w)), "(1 5 3)");
  for (const p of S(6)) assert.ok(moved(commutator(perm(6, [0, 1, 2]), p)) <= 6);
  for (const p of S(5)) assert.ok(same(mul(p, inv(p)), id(5)));
});

test("a class of even permutations falls apart exactly if nothing odd goes unnoticed", () => {
  for (const n of [4, 5, 6]) {
    const all = S(n);
    const seen = new Set<string>();
    for (const x of all) {
      const l = cycles(x, true).map((c) => c.length).sort((a, b) => b - a);
      if (seen.has(l.join())) continue;
      seen.add(l.join());
      const full = new Set(all.map((g) => conj(g, x).join()));
      const half = new Set(all.filter((g) => !odd(g)).map((g) => conj(g, x).join()));
      assert.equal(full.size, shapes(l));
      assert.equal(isEven(l), !odd(x));
      assert.equal(half.size, unnoticed(l) ? full.size : full.size / 2, l.join());
      // Turning every circle round takes the exchanges counted, up to the sign that goes unnoticed.
      if (!unnoticed(l)) assert.equal(half.has(inv(x).join()), exchanges(l) % 2 === 0, l.join());
    }
  }
});

test("the notes on the days can be multiplied, and each column has one note", () => {
  for (const a of S(4)) for (const b of S(4)) assert.ok(same(note(mul(a, b)), mul(note(a), note(b))));
  assert.equal(COLUMNS.length, 6);
  assert.equal(new Set(COLUMNS.flat().map(String)).size, 24);
  for (const c of COLUMNS) for (const p of c) assert.ok(same(note(p), note(c[0])));
});

test("numbers of values of drawn formulas", () => {
  const pairs: Term[] = [[0, 1, 1], [2, 3, 1]];
  assert.equal(values(pairs, 4).length, 3);
  assert.equal(values(pairs, 5).length, 15);
  assert.equal(values([], 5).length, 1);
  const met = new Set<number>();
  let seed = 5;
  for (let t = 0; t < 1500; t++) {
    let f: Term[] = [];
    for (let k = 0; k < 6; k++) {
      seed = (seed * 48271) % 2147483647;
      const [a, b] = [seed % 5, (seed >> 4) % 5];
      if (a !== b) f = touch(f, a, b);
    }
    met.add(values(f, 5).length);
  }
  for (const c of met) assert.ok(120 % c === 0 && ![2, 3, 4, 6, 8].includes(c), String(c));
});

test("in the endless hotel the number left has the parity of the step, in a finite action it is even", () => {
  for (let m = 0; m < 64; m++)
    for (const step of [1, 2, 3]) {
      const some = [0, 1, 2, 3, 4, 5].filter((i) => (m >> i) & 1).map((i) => i - 2);
      assert.equal(left({ some, tail: true }, step).length % 2, step % 2);
      assert.equal(left({ some, tail: false }, step).length % 2, 0);
    }
});
