import assert from "node:assert/strict";
import test from "node:test";
import { gcd, mod, upTo, valueAt } from "../../components/study/hands/ring-quotient/integers.ts";
import { at, conflict, digits, fitting, powers, recover, sums, through } from "../../components/study/hands/ring-free/count.ts";
import { idempotents, inside, multiples, run } from "../../components/study/hands/ring-splitting/idempotents.ts";
import { diagonal, minors, partAt, primesOf, rank, worker } from "../../components/study/hands/ring-near/primes.ts";

const lists = (n: number, k: number): number[][] => (k ? lists(n, k - 1).flatMap((l) => upTo(n).map((x) => [...l, x])) : [[]]);

test("every die is found from its sums with an ordinary one", () => {
  for (const d of lists(4, 6)) {
    const die = d.map((x) => 2 * x + 1);
    const steps = recover(sums([1, 2, 3, 4, 5, 6], die));
    assert.deepEqual(steps.flatMap((s) => Array(s.cases).fill(s.face)), [...die].sort((a, b) => b - a));
    assert.ok(steps.every((s) => s.left.every((c) => c >= 0)));
  }
});

test("one rule gives all powers", () => {
  for (const [u, v] of lists(4, 2))
    for (let n = 2; n < 17; n++)
      for (const s of upTo(n).filter((x) => mod(x * x - u * x - v, n) === 0)) {
        let p = 1;
        for (const [a, b] of powers(u, v, 8)) assert.equal(mod(a * s + b, n), (p = mod(p * s, n)));
      }
});

test("which functions on a clock have a polynomial, by listing all polynomials", () => {
  for (const [n, degree] of [[2, 2], [3, 3], [4, 4], [5, 5], [6, 4]]) {
    const all = new Set(lists(n, degree).map((c) => `${upTo(n).map((x) => valueAt(c, x, n))}`));
    for (const h of lists(n, n)) {
      const p = through(h);
      assert.equal(!!p, all.has(`${h}`));
      assert.equal(!!p, !conflict(h));
      if (p) assert.deepEqual(upTo(n).map((x) => valueAt(p, x, n)), h);
    }
  }
  for (const h of lists(7, 3)) assert.deepEqual(upTo(7).map((x) => valueAt(through([...h, 1, 0, 6, 2])!, x, 7)), [...h, 1, 0, 6, 2]);
});

test("two questions name a polynomial, unless a coefficient is negative; then the value at 1 shows it", () => {
  for (const c of lists(13, 4).map((l) => l.map((x) => x - 3))) {
    const one = at(c, 1);
    let base = 10;
    while (base <= Math.abs(one)) base *= 10;
    const v = at(c, base);
    if (v < 0) assert.ok(c.some((x) => x < 0));
    else {
      const d = digits(v, base);
      assert.equal(at(d, base), v);
      const right = c.every((x, k) => x === (d[k] ?? 0));
      assert.equal(right, c.every((x) => x >= 0));
      if (!right) assert.notEqual(at(d, 1), one);
    }
  }
});

test("two people know nothing, three know the secret", () => {
  const p = [7, 4, 9];
  const who = (l: number[]) => fitting(l.map((x) => [x, valueAt(p, x, 11)]));
  assert.deepEqual(who([]), Array(11).fill(121));
  assert.deepEqual(who([3]), Array(11).fill(11));
  assert.deepEqual(who([2, 5]), Array(11).fill(1));
  assert.deepEqual(who([1, 2, 5]), upTo(11).map((t) => (t === 7 ? 1 : 0)));
});

test("idempotents, powers and pieces", () => {
  for (let n = 2; n <= 60; n++) {
    for (const e of upTo(n)) {
      const [a, b] = [multiples(e, n).length, multiples(mod(1 - e, n), n).length];
      assert.equal(a * b === n, idempotents(n).includes(e));
      assert.ok(a * b >= n);
      const { list, from, long, at: k } = run(e, n);
      assert.ok(k <= list.length && k >= from && k % long === 0);
      assert.ok(idempotents(n).includes(list[k - 1]));
      assert.equal(list.filter((x) => idempotents(n).includes(x)).length, 1);
    }
    // Whichever way one splits, the end is the same.
    const ends = new Set<string>();
    const go = (pieces: number[]) => {
      const e = pieces.find((p) => inside(p, n).length);
      if (e === undefined) return void ends.add(`${[...pieces].sort((x, y) => x - y)}`);
      for (const f of inside(e, n)) go(pieces.flatMap((p) => (p === e ? [f, mod(e - f, n)] : [p])));
    };
    go([1]);
    assert.equal(ends.size, 1);
    assert.equal([...ends][0].split(",").length, primesOf(n).length);
  }
});

test("near a prime number: hours, numbers that do the work, ranks", () => {
  for (let n = 1; n < 37; n++)
    for (const p of [2, 3, 5, 7, 0])
      for (const x of upTo(n)) assert.equal(x % partAt(n, p) === 0, upTo(n + 1).some((u) => u && (p ? u % p : 1) && (u * x) % n === 0));
  for (let k = 1; k < 31; k++) for (const x of upTo(61)) assert.equal(worker(x, k), upTo(k + 1).find((r) => r && (r * x) % k === 0));
  for (const l of lists(5, 6).filter((_, i) => i % 7 === 0)) {
    const m = l.map((x) => x - 2);
    for (const p of [2, 3, 5]) {
      // The rank modulo p from the number of different combinations of the two rows.
      const span = new Set(lists(p, 2).map(([s, t]) => `${[0, 1, 2].map((j) => mod(s * m[j] + t * m[j + 3], p))}`)).size;
      assert.equal(p ** rank(m, p), span);
      const g = (rank(m) === 2 ? minors(m) : m).reduce(gcd, 0);
      if (rank(m)) assert.equal(rank(m, p) < rank(m), primesOf(g).includes(p));
    }
  }
  assert.deepEqual(diagonal([40, 42, 39], 50), [[39, 1], [1, 5], [2, 10], [8, 30]]);
  for (const [a, b, c, d] of lists(5, 4)) {
    const [r, real] = [[a, b, c], Math.max(a, b, c) + d];
    const list = diagonal(r, real).flatMap(([times, v]) => Array(times).fill(v));
    assert.equal(list.length, real);
    [2, 3, 5].forEach((p, i) => assert.equal(list.filter((v) => v % p).length, r[i]));
  }
});
