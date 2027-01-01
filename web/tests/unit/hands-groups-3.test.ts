import assert from "node:assert/strict";
import test from "node:test";
import { back, down, onward, steps } from "../../components/study/hands/grp-actions/beads.ts";
import { bracelets, choose, coreIndices, divisors, factorial, isPrime, mirrored, necklaces, orbitSizes, primeOf, smallestPrime, turned, unitSums } from "../../components/study/hands/grp-actions/numbers.ts";
import { ORDERS, S3, act, difference } from "../../components/study/hands/grp-actions/orders-of-three.ts";
import { BUILDERS, fixedBy, howMany, total, twins } from "../../components/study/hands/grp-actions/pieces.ts";
import { type Point, shown, total as arrive, triple } from "../../components/study/hands/grp-actions/weights.ts";
import { determinant, fraction, SQUARES } from "../../components/study/hands/grp-small-simple/eight.ts";
import { involutions, known, pairsFor } from "../../components/study/hands/grp-small-simple/pairs.ts";
import { allowed, fits, gcd, left, multiplied, phi, power, room, roots, test as verdictOf } from "../../components/study/hands/grp-sylow/numbers.ts";
import { invertible, lines, orderOf, pairings, slides, times } from "../../components/study/hands/grp-sylow/plane.ts";
import { fullPower, keeps, orbitsOf, pieces, primesOf, sylows, sylowsIn, translationOrbits } from "../../components/study/hands/grp-sylow/sylow.ts";
import { alternating, centraliser, centre, classes, closure, conj, conjugates, core, cyclic, dihedral, elements, families, generated, isNormal, isSubgroup, leftCosets, meet, moved, mul, normaliser, orbits, order, quaternions, rightCosets, same, subgroups, symmetric, upTo } from "../../components/study/hands/grp-shared/groups.ts";

const GROUPS = [symmetric(3, "S₃"), dihedral(4, "D₄"), quaternions(), alternating(4, "A₄"), symmetric(4, "S₄"), dihedral(6, "D₆")];
const words = <T>(letters: T[], n: number): T[][] => (n ? words(letters, n - 1).flatMap((w) => letters.map((x) => [...w, x])) : [[]]);

test("each group is a group, and its table is the product of its permutations, the right one first", () => {
  assert.deepEqual(GROUPS.map(order), [6, 8, 8, 12, 24, 12]);
  for (const g of GROUPS) {
    const all = elements(g);
    assert.equal(new Set(g.names).size, order(g));
    for (const a of all) {
      assert.deepEqual([mul(g, a, 0), mul(g, 0, a), mul(g, a, g.inv[a])], [a, a, 0]);
      for (const b of all) assert.deepEqual(g.perms[mul(g, a, b)], g.perms[b].map((x) => g.perms[a][x]));
    }
  }
});

test("subgroups: exactly the subsets that hold e and are closed", () => {
  for (const g of GROUPS.slice(0, 4)) {
    const found = new Set(subgroups(g).map((h) => h.join()));
    let n = 0;
    for (let bits = 0; bits < 2 ** order(g); bits++) {
      const s = elements(g).filter((x) => (bits >> x) & 1);
      if (!isSubgroup(g, s)) continue;
      n++;
      assert.ok(found.has(s.join()));
    }
    assert.equal(found.size, n);
  }
  assert.equal(subgroups(symmetric(4, "S₄")).length, 30);
});

test("cosets, conjugates, cores and classes agree with their definitions", () => {
  for (const g of GROUPS) {
    const all = elements(g);
    for (const h of subgroups(g)) {
      const left = leftCosets(g, h);
      assert.ok(left.every((c) => c.every((x) => c.every((y) => h.includes(mul(g, g.inv[x], y))))));
      assert.ok(rightCosets(g, h).every((c) => c.every((x) => c.every((y) => h.includes(mul(g, x, g.inv[y]))))));
      assert.equal(left.length, order(g) / h.length);
      assert.equal(isNormal(g, h), all.every((a) => h.every((x) => h.includes(conj(g, a, x)))));
      assert.equal(conjugates(g, h).length, order(g) / normaliser(g, h).length);
      // The core is what moves no coset.
      assert.ok(same(core(g, h), all.filter((x) => moved(g, x, left).every((t, i) => t === i))));
      // The union of the conjugates is the whole group only if H is.
      const union = new Set(conjugates(g, h).flat());
      assert.equal(union.size === order(g), h.length === order(g));
      assert.ok(union.size <= left.length * (h.length - 1) + 1);
    }
    for (const c of classes(g)) assert.equal(c.length * centraliser(g, c[0]).length, order(g));
    assert.equal(classes(g).filter((c) => c.length === 1).length, centre(g).length);
    assert.equal(orbits(g.points, g.perms).flat().length, g.points);
  }
});

test("multiplying right cosets on the left has a meaning for g exactly if g carries H to itself", () => {
  for (const g of GROUPS)
    for (const h of subgroups(g)) {
      const sets = rightCosets(g, h);
      for (const x of elements(g)) {
        const agree = sets.every((s) => new Set(s.map((y) => sets.findIndex((t) => t.includes(mul(g, x, y))))).size === 1);
        assert.equal(agree, normaliser(g, h).includes(x));
      }
    }
});

test("the row of an element is a column exactly if the element is central", () => {
  for (const g of GROUPS) for (const a of elements(g)) assert.equal(elements(g).some((b) => elements(g).every((x) => mul(g, a, x) === mul(g, x, b))), centre(g).includes(a));
});

test("a class in a normal subgroup N falls into [G : N C(x)] pieces", () => {
  for (const g of GROUPS)
    for (const n of subgroups(g).filter((h) => isNormal(g, h)))
      for (const c of classes(g, n)) {
        const with_ = centraliser(g, c[0]);
        assert.equal(classes(g, c, n).length, (order(g) * meet(with_, n).length) / (n.length * with_.length));
      }
});

test("pieces: fixed points as in the groups, the number of actions, and the twins, against a list of all", () => {
  const g = symmetric(3, "S₃");
  const kinds = [upTo(6), closure(g, [4]), closure(g, [1]), [0]];
  kinds.forEach((h, i) => {
    const sets = leftCosets(g, h);
    assert.equal(sets.length, BUILDERS[0].kinds[i].points);
    assert.deepEqual([0, 1, 4].map((x) => moved(g, x, sets).filter((t, j) => t === j).length), BUILDERS[0].kinds[i].fixed);
  });
  for (const b of BUILDERS) {
    const all = words(upTo(5), b.kinds.length).filter((n) => total(b, n) <= 8);
    for (let m = 1; m <= 4; m++) assert.equal(howMany(b, m), all.filter((n) => total(b, n) === m).length);
    for (const n of all) {
      const others = words(upTo(9), b.kinds.length).filter((x) => x.join() !== n.join() && fixedBy(b, x).join() === fixedBy(b, n).join());
      assert.deepEqual(twins(b, n).map(String).sort(), others.map(String).sort());
    }
  }
});

test("numbers: cores, orbits, primes and sums of fractions", () => {
  assert.deepEqual(coreIndices(36, 4), [4, 12]);
  assert.deepEqual(coreIndices(75, 3), [3]);
  assert.deepEqual(orbitSizes(35, 4), [1]);
  assert.deepEqual([smallestPrime(35), primeOf(27), primeOf(12), primeOf(1), isPrime(1), isPrime(7)], [5, 3, 0, 0, false, true]);
  assert.deepEqual([divisors(12), factorial(5), choose(12, 9)], [[1, 2, 3, 4, 6, 12], 120, 220]);
  assert.deepEqual([1, 2, 3, 4].map((k) => unitSums(k).length), [1, 1, 3, 14]);
  assert.equal(Math.max(...unitSums(4).flat()), 42);
  const slow: string[] = [];
  for (let a = 1; a <= 4; a++) for (let b = a; b <= 12; b++) for (let c = b; c <= 24; c++) for (let d = c; d <= 60; d++) if (b * c * d + a * c * d + a * b * d + a * b * c === a * b * c * d) slow.push([a, b, c, d].join());
  assert.deepEqual(unitSums(4).map(String).sort(), slow.sort());
});

test("beads: cycles, necklaces and bracelets, against a list of all colourings", () => {
  for (let n = 3; n <= 7; n++)
    for (let k = 1; k <= 3; k++) {
      const all = words(upTo(k), n);
      const turns = (w: number[]) => upTo(n).map((j) => w.map((_, i) => w[(i + j) % n]).join());
      const least = (ws: string[]) => [...ws].sort()[0];
      assert.equal(necklaces(n, k), new Set(all.map((w) => least(turns(w)))).size);
      assert.equal(bracelets(n, k), new Set(all.map((w) => least([...turns(w), ...turns([...w].reverse())]))).size);
      for (let j = 0; j < n; j++) {
        assert.equal(k ** turned(n, j).length, all.filter((w) => w.every((x, i) => x === w[(i + j) % n])).length);
        assert.equal(k ** mirrored(n, j), all.filter((w) => w.every((x, i) => x === w[(j - i + n) % n])).length);
      }
    }
});

test("columns: what stays, and with four rows what is back after two turns", () => {
  const all = words([false, true], 8);
  for (let k = 0; k <= 8; k++) {
    const mine = all.filter((w) => w.filter(Boolean).length === k).map((w) => upTo(4).map((r) => [w[2 * r], w[2 * r + 1]]));
    const times = mine.map((t) => back(t, down));
    const stay = k % 4 ? 0 : choose(2, k / 4);
    assert.equal(times.filter((x) => x === 1).length, stay);
    assert.equal(times.filter((x) => x === 2).length, k % 2 ? 0 : choose(4, k / 2) - stay);
  }
});

test("tours: with p points p − 1 stay, and with six there are families of 1, 2, 3 and 6", () => {
  const orders = (xs: number[]): number[][] => (xs.length ? xs.flatMap((x) => orders(xs.filter((y) => y !== x)).map((r) => [x, ...r])) : [[]]);
  const families = (n: number) => {
    const c: Record<number, number> = {};
    for (const r of orders(upTo(n - 1).map((x) => x + 1))) {
      const t = [0, ...r];
      const b = back(t, onward);
      c[b] = (c[b] ?? 0) + 1;
      if (b === 1) assert.equal(new Set(steps(t)).size, 1);
    }
    return c;
  };
  assert.deepEqual(families(5), { 1: 4, 5: 20 });
  assert.deepEqual(families(6), { 1: 2, 2: 4, 3: 6, 6: 108 });
  assert.deepEqual(families(7), { 1: 6, 7: 714 });
});

test("orders of three things: an action with exactly one element from any order to any other", () => {
  for (const w of ORDERS) {
    assert.equal(act(0, w), w);
    for (const v of ORDERS) {
      assert.equal(elements(S3).filter((g) => act(g, v) === w).length, 1);
      assert.equal(act(difference(w, v), v), w);
    }
    for (const a of elements(S3)) for (const b of elements(S3)) assert.equal(act(mul(S3, a, b), w), act(a, act(b, w)));
  }
});

test("weights: with the sum 1 the origin does not matter, and what is shown adds up to 1", () => {
  const ps: Point[] = [[170, 150], [340, 130], [290, 250]];
  for (const p of [[280, 170], [20, 380], [500, 30], [170, 150]] as Point[]) {
    const t = triple(p, ps)!;
    for (const o of [[0, 0], [400, 90]] as Point[]) arrive(o, ps, t).forEach((x, i) => assert.ok(Math.abs(x - p[i]) < 1e-6));
    assert.equal(shown(t).reduce((a, x) => a + Math.round(100 * x), 0), 100);
    shown(t).forEach((x, i) => assert.ok(Math.abs(x - t[i]) <= 0.0151));
  }
  assert.deepEqual(arrive([10, 20], ps, [1, 1, 0]), [500, 260]);
  assert.equal(triple([0, 0], [[0, 0], [1, 1], [2, 2]]), null);
});

test("Sylow subgroups: maximal p-subgroups, all conjugate, and their numbers as the theorem has them", () => {
  for (const g of [...GROUPS, alternating(5, "A₅"), dihedral(10, "D₁₀"), cyclic(12, "C₁₂")])
    for (const p of primesOf(order(g))) {
      const all = sylows(g, p);
      assert.ok(all.every((s) => s.length === fullPower(order(g), p) && isSubgroup(g, s)));
      assert.equal(all.length, conjugates(g, all[0]).length);
      assert.ok(allowed(order(g), p).includes(all.length));
      // One of them stays under itself, and the orbit of R has [S : S ∩ R] members.
      for (const o of orbitsOf(g, all, all[0])) assert.ok(o.every((i) => o.length === all[0].length / meet(all[0], all[i]).length));
      for (const h of families(g)) {
        const mine = subgroups(g).filter((k) => k.length === fullPower(h.length, p) && k.every((x) => h.includes(x)));
        assert.deepEqual(sylowsIn(g, h, p).map(String).sort(), mine.map(String).sort());
      }
    }
});

test("translated subsets: the least orbits are the cosets of the subgroups of that size", () => {
  for (const g of [cyclic(12, "C₁₂"), dihedral(6, "D₆"), alternating(4, "A₄"), symmetric(3, "S₃")])
    for (let k = 1; k < order(g); k++) {
      const n = order(g);
      const all = translationOrbits(g, k);
      assert.equal(all.reduce((s, [size, many]) => s + size * many, 0), choose(n, k));
      assert.ok(all.every(([size]) => size * k >= n));
      assert.equal(all.find(([size]) => size * k === n)?.[1] ?? 0, n % k ? 0 : subgroups(g).filter((h) => h.length === k).length);
    }
  const a4 = alternating(4, "A₄");
  for (let bits = 1; bits < 4096; bits += 7) {
    const s = elements(a4).filter((x) => (bits >> x) & 1);
    const h = keeps(a4, s);
    assert.ok(isSubgroup(a4, h) && s.length % h.length === 0);
    assert.equal(pieces(a4, s).length, s.length / h.length);
    assert.deepEqual(pieces(a4, s).flat().sort((a, b) => a - b), s);
  }
});

test("orders: one group only, the four tests, and the numbers they leave", () => {
  for (let n = 1; n <= 300; n++) assert.equal(gcd(n, phi(n)) === 1, !room(n).square && !room(n).pair);
  const silent = upTo(201).slice(2).filter((n) => !verdictOf(n).by);
  assert.deepEqual(silent, [56, 60, 105, 120, 132, 144, 168, 180]);
  assert.deepEqual([12, 30, 20, 36, 49].map((n) => verdictOf(n).by), [4, 2, 3, 4, 1]);
  assert.deepEqual([fits(60, 5), fits(60, 4), fits(168, 7), fits(400, 401)], [true, false, true, true]);
});

test("multipliers: the maps cx + d are counted, and the rules leave what a list of cosets leaves", () => {
  for (const [p, q] of [[3, 7], [3, 5], [2, 5], [5, 11], [3, 13]])
    for (let c = 1; c < q; c++) {
      const k = multiplied(c, q)[0].length;
      const g = generated("", q, [upTo(q).map((x) => (x + 1) % q), upTo(q).map((x) => (c * x) % q)]);
      assert.equal(order(g), k * q);
      assert.equal(roots(p, q).includes(c), p % k === 0);
      if (k === p) assert.equal(subgroups(g).filter((h) => h.length === p).length, q);
      // In the rules aʳ = a for r = cᵖ; so a = e unless r = 1.
      assert.equal(left(p, q, c), power(c, p, q) === 1 ? p * q : p);
    }
});

test("the plane with nine points: matrices, lines, slides and pairings", () => {
  const all = invertible();
  assert.equal(all.length, 48);
  assert.equal(new Set(all.map((m) => lines(m).join())).size, 24);
  assert.equal(all.filter((m) => orderOf(m) === 3).length, 8);
  for (const m of all) {
    if (orderOf(m) === 3) assert.ok(slides(m) >= 0);
    else if (orderOf(m) > 1) assert.equal(slides(m), -1);
    // Of order 6 are the slides times −1.
    if (orderOf(m) === 6) assert.ok(slides(m.map((x) => -x + 0) as typeof m) >= 0);
    const stay = pairings(lines(m)).filter((j, i) => i === j).length;
    assert.equal(stay === 0, orderOf(m) % 3 === 0);
    for (const n of all) assert.deepEqual(lines(times(m, n)), lines(n).map((l) => lines(m)[l]));
  }
  for (const i of [0, 1, 2]) assert.equal(all.filter((m) => pairings(lines(m))[i] === i).length, 16);
});

test("A₅: the orders of its subgroups, and six points that no element of order 3 leaves alone", () => {
  const g = alternating(5, "A₅");
  assert.deepEqual([...new Set(subgroups(g).map((h) => h.length))].sort((a, b) => a - b), [1, 2, 3, 4, 5, 6, 10, 12, 60]);
  const six = sylows(g, 5);
  for (const x of elements(g).slice(1)) {
    const stay = orbitsOf(g, six, closure(g, [x])).filter((o) => o.length === 1).length;
    assert.equal(stay, { 2: 2, 3: 0, 5: 1 }[closure(g, [x]).length]);
  }
});

test("products of two involutions: at most as many ways as elements commute", () => {
  for (const g of [dihedral(5, "D₅"), alternating(5, "A₅"), symmetric(4, "S₄"), dihedral(6, "D₆"), alternating(4, "A₄")]) {
    const t = involutions(g);
    for (const z of elements(g)) {
      const pairs = pairsFor(g, z);
      assert.equal(pairs.length, t.flatMap((x) => t.filter((y) => mul(g, x, y) === z)).length);
      assert.ok(pairs.length <= centraliser(g, z).length);
      const c = centraliser(g, z);
      if (pairs.length) assert.ok(leftCosets(g, c).some((s) => pairs.every(([x]) => s.includes(x))));
    }
    for (const x of t) {
      const { m, n, index } = known(g, x);
      if (n > 1) assert.ok(index < 2 * m * m);
    }
  }
});

test("eight points: the maps with a square determinant are 168 even permutations, the others are odd", () => {
  const seven = upTo(7);
  const found = { in: new Set<string>(), out: new Set<string>() };
  for (const a of seven) for (const b of seven) for (const c of seven) for (const d of seven) {
    const m = [a, b, c, d];
    if (!determinant(m)) continue;
    const p = fraction(m);
    assert.equal(new Set(p).size, 8);
    const odd = orbits(8, [p]).length % 2 === 1;
    const inside = SQUARES.includes(determinant(m));
    assert.equal(odd, !inside);
    found[inside ? "in" : "out"].add(p.join());
  }
  assert.deepEqual([found.in.size, found.out.size], [168, 168]);
  // Each t(z) = k/z turns z ↦ 2z round.
  const q = fraction([2, 0, 0, 1]);
  for (const k of seven.slice(1)) {
    const t = fraction([0, k, 1, 0]);
    assert.deepEqual(upTo(8).map((z) => t[q[t[z]]]), upTo(8).map((z) => q.indexOf(z)));
  }
});
