import assert from "node:assert/strict";
import test from "node:test";
import * as clock from "../../components/study/hands/ring-cancel/residues.ts";
import { det, fraction, inverse, minus, paths, roundTrip, times, unit, type Table } from "../../components/study/hands/ring-cancel/tables.ts";
import { climb, reduce, shorten, type Letter } from "../../components/study/hands/ring-cancel/words.ts";

const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);

test("clocks: zero divisors, units, columns, ones of a part and square roots of one, against the definitions", () => {
  for (const n of upTo(40).map((x) => x + 1)) {
    const all = upTo(n);
    const zero = all.filter((a) => a && all.some((b) => b && (a * b) % n === 0));
    assert.deepEqual(clock.zeroDivisors(n), zero);
    if (zero.length) assert.ok(n <= (zero.length + 1) ** 2);
    for (const a of all) {
      assert.equal(clock.inverse(n, a) !== undefined, clock.gcd(a, n) === 1);
      const columns = clock.columns(n, a);
      assert.equal(columns[0].value, 0);
      assert.ok(columns.every((c) => c.from.length === clock.gcd(a, n)));
      assert.equal(columns.flatMap((c) => c.from).length, n);
    }
    for (const d of clock.divisors(n)) {
      const part = all.filter((x) => x % d === 0);
      const one = part.find((e) => part.every((s) => (e * s) % n === s));
      assert.equal(clock.oneOf(n, d), one);
      assert.equal(one !== undefined, clock.gcd(d, n / d) === 1);
      if (one !== undefined) assert.equal(one % (n / d), 1 % (n / d));
    }
    const parts = clock.primePowers(n);
    assert.equal(parts.reduce((x, { q }) => x * q, 1), n);
    assert.equal(clock.rootsOfOne(n).length, parts.reduce((x, { q }) => x * clock.rootsOfOne(q).length, 1));
    // An extra root x splits n: gcd(x − 1, n) is neither 1 nor n.
    for (const x of clock.rootsOfOne(n)) if (x !== 1 % n && x !== n - 1) assert.ok(clock.gcd(x - 1, n) > 1 && clock.gcd(x - 1, n) < n);
  }
});

test("the formula for powers: a law exactly for a prime and its powers, and the accidents are those where each hour is its own power", () => {
  const accidents: string[] = [];
  for (let m = 2; m <= 12; m++)
    for (let k = 2; k <= 12; k++) {
      const [first] = clock.primePowers(m);
      const powers = clock.primePowers(k);
      const law = clock.row(k, m).slice(1, -1).every((c) => !c);
      assert.equal(law, first.q === m && first.p === m && powers.length === 1 && powers[0].p === m, `${m} ${k}`);
      if (law) assert.equal(clock.failure(m, k), undefined);
      else if (!clock.failure(m, k)) {
        accidents.push(`${m} ${k}`);
        for (const a of upTo(m)) assert.equal(clock.power(a, k, m), a);
      }
    }
  assert.ok(accidents.includes("6 3"));
});

test("words in D and J: the short form does what the word does, and does not depend on the order of the steps", () => {
  const words = (n: number): Letter[][] => (n ? words(n - 1).flatMap((w) => [["D" as const, ...w], ["J" as const, ...w]]) : [[]]);
  for (let n = 0; n <= 8; n++)
    for (const w of words(n)) {
      const { i, j } = reduce(w);
      const short: Letter[] = [...upTo(i).map(() => "J" as const), ...upTo(j).map(() => "D" as const)];
      for (const k of upTo(12)) assert.equal(climb(w, k), climb(short, k));
      let s = w;
      for (let t = shorten(s); t !== s; t = shorten(s)) s = t;
      assert.deepEqual(s, short);
    }
});

test("nets of three points: the inverse counts paths, and a round trip exactly if no power is 0", () => {
  for (let c = 0; c < 512; c++) {
    const a: Table = upTo(3).map((i) => upTo(3).map((j) => (c >> (3 * i + j)) & 1));
    const cube = times(times(a, a), a);
    assert.equal(cube.flat().every((x) => !x), roundTrip(a) === undefined);
    const trip = roundTrip(a);
    if (trip) assert.ok(trip[0] === trip.at(-1) && trip.slice(1).every((v, k) => a[trip[k]][v]));
    const one = minus(unit(3), a);
    const inv = inverse(one);
    assert.equal(!inv, det(one) === 0);
    if (inv) assert.deepEqual(times(one, inv.top), unit(3).map((r) => r.map((x) => (x ? inv.over : 0))));
    if (!trip) for (const i of upTo(3)) for (const j of upTo(3)) assert.equal(paths(a, i, j).length, inv!.top[i][j] / inv!.over + 0);
  }
  assert.deepEqual([fraction(2, -4), fraction(0, 3), fraction(6, 3)], ["−1/2", "0", "2"]);
});
