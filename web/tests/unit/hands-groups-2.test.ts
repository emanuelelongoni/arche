import assert from "node:assert/strict";
import test from "node:test";
import { A4, D4, Q8, S3, S4, all, at, clock, conj, doubleCosets, generated, inverse, isNormal, isSubgroup, leftCosets, middle, order, overlap, products, rightCosets, same, size, sorted, subgroups, touch, translates, ways } from "../../components/study/hands/grp-cosets/groups.ts";
import { areCosets, blocks, byCosets, clash, mixed, recolour, thrown } from "../../components/study/hands/grp-cosets/blocks.ts";
import { centraliser, checks, classes, closure, image, normaliser } from "../../components/study/hands/grp-cosets/carried.ts";
import { SETTINGS, bothSides, carried, change, choices, complements, cosetsOf, named, slip } from "../../components/study/hands/grp-cosets/points.ts";
import { gcd, lcm, least, power, rounds, shuffled, solve, units, walk } from "../../components/study/hands/grp-cosets/whole.ts";
import { C, MAPS, TRIPLES, actions, candidates, direct, homs, kernel, powMod, quotient, split, traces, twisted } from "../../components/study/hands/grp-products/builds.ts";
import { automorphisms, breaks, centre, classSizes, commuting, factorial, powers, relations, sameImage, sending, tally } from "../../components/study/hands/grp-products/twists.ts";
import { SPLIT, moves } from "../../components/study/hands/grp-cosets/split.ts";

const GROUPS = [S3, S4, A4, D4, Q8, clock(12), clock(6)];

test("cosets: the tables are groups, and products are taken from right to left", () => {
  for (const g of GROUPS) {
    for (const a of all(g)) {
      assert.deepEqual([g.t[a][0], g.t[0][a], g.t[a][inverse(g, a)]], [a, a, 0]);
      for (const b of all(g)) for (const c of all(g)) assert.equal(g.t[g.t[a][b]][c], g.t[a][g.t[b][c]]);
    }
    assert.equal(new Set(g.names).size, size(g));
  }
  assert.equal(S3.names[S3.t[at(S3, "(1 3)")][at(S3, "(1 2)")]].replaceAll("\u00a0", " "), "(1 2 3)");
  // rs = sr⁻¹, and s · sr = r
  assert.equal(D4.names[D4.t[at(D4, "r")][at(D4, "s")]], "sr³");
  assert.equal(D4.names[D4.t[at(D4, "s")][at(D4, "sr")]], "r");
  assert.equal(Q8.names[Q8.t[1][2]], "k");
  assert.deepEqual([S3, D4, Q8, clock(12), A4, S4].map((g) => subgroups(g).length), [6, 10, 6, 6, 10, 30]);
});

test("cosets: two subgroups, the size of their product, how often each element is written, double cosets", () => {
  for (const g of [S3, D4, Q8, clock(12)])
    for (const h of subgroups(g))
      for (const k of subgroups(g)) {
        const hk = products(g, h, k);
        for (const x of hk) assert.equal(ways(g, h, k, x).length, h.filter((y) => k.includes(y)).length);
        assert.equal(same(hk, products(g, k, h)), isSubgroup(g, hk));
        assert.equal(doubleCosets(g, h, k).flat().length, size(g));
        for (const x of all(g)) {
          assert.equal(middle(g, h, x, k).length * overlap(g, h, x, k).length, h.length * k.length);
          for (const y of middle(g, h, x, k)) assert.equal(overlap(g, h, y, k).length, overlap(g, h, x, k).length);
        }
        assert.ok(isSubgroup(g, touch(g, h, k.at(-1)!)));
      }
});

test("cosets: a subset with e is a subgroup exactly when its translates do not overlap, and every element is covered equally often", () => {
  for (const g of [S3, D4, clock(6)])
    for (let bits = 0; bits < 2 ** (size(g) - 1); bits++) {
      const s = all(g).filter((x) => x === 0 || (bits >> (x - 1)) & 1);
      const t = translates(g, s);
      assert.equal(t.reduce((n, p) => n + p.set.length, 0) === size(g), isSubgroup(g, s));
      for (const x of all(g)) assert.equal(t.filter((p) => p.set.includes(x)).length * size(g), t.length * s.length);
    }
});

test("cosets: blocks multiply exactly when they are the cosets of a normal subgroup", () => {
  for (const g of [S3, clock(6), Q8])
    for (const h of subgroups(g)) {
      const c = byCosets(g, h);
      assert.equal(clash(g, c) === null, isNormal(g, h));
      assert.equal(mixed(g, c) === 0, isNormal(g, h));
      assert.equal(thrown(g, h) === null, isNormal(g, h));
      assert.equal(isNormal(g, h), leftCosets(g, h).every((p) => rightCosets(g, h).some((q) => same(p, q))));
    }
  // All cuts of S₃ into at most six blocks.
  const cuts = (n: number): number[][] => (n ? cuts(n - 1).flatMap((c) => [...Array(Math.max(-1, ...c) + 2).keys()].map((b) => [...c, b])) : [[]]);
  assert.equal(cuts(6).length, 203);
  assert.equal(cuts(6).filter((c) => !clash(S3, c)).length, 3);
  for (const c of cuts(6)) if (!clash(S3, c)) assert.ok(areCosets(S3, c));
  // One element goes round through all other blocks and one of its own.
  let c = byCosets(S3, [0, 1]);
  const seen = new Set<string>();
  for (let i = 0; i < 8; i++) seen.add(JSON.stringify(blocks(S3, (c = recolour(S3, c, 1, 6)))));
  assert.equal(seen.size, 4);
});

test("cosets: what permutations do to the three splittings respects products, and the kernel has four elements", () => {
  assert.equal(SPLIT.length, 3);
  const m = S4.lists.map(moves);
  for (const a of all(S4)) for (const b of all(S4)) assert.deepEqual(m[S4.t[a][b]], m[b].map((x) => m[a][x]));
  const v = all(S4).filter((x) => m[x].join() === "0,1,2");
  assert.ok(isNormal(S4, v) && v.length === 4);
  assert.equal(new Set(m.map(String)).size, 6);
  assert.ok(all(S4).every((a) => v.every((x) => v.includes(conj(S4, a, x)))));
  assert.equal(order(S4, at(S4, "(1 2 3 4)")), 4);
  assert.equal(generated(S4, [at(S4, "(1 2 3 4)"), at(S4, "(1 3)")]).length, 8);
});

test("cosets: one point in every coset, what is carried, and the subgroups among the choices", () => {
  for (const s of Object.values(SETTINGS)) {
    const c = cosetsOf(s);
    assert.ok(bothSides(s, s.points) || !isNormal(s.g, s.h));
    assert.ok(c.every((p) => p.filter((x) => s.points.includes(x)).length === 1), s.name);
    for (const x of all(s.g)) {
      const [t, h] = named(s, s.points, x);
      assert.ok(s.points.includes(t) && s.h.includes(h) && s.g.t[t][h] === x);
    }
    if (s.h.length ** c.length > 300) continue;
    const every = choices(s);
    assert.equal(every.length, s.h.length ** c.length);
    const good = every.filter((p) => isSubgroup(s.g, p));
    assert.deepEqual(new Set(good.map((p) => sorted(p).join())), new Set(complements(s).map((u) => u.join())));
    for (const p of every) assert.equal(carried(s, p).length === 0, isSubgroup(s.g, p));
  }
  const count = (k: string) => complements(SETTINGS[k]).length;
  assert.deepEqual(["z12", "z8", "z4", "z6", "a3", "s3", "d4z", "q8", "q8z"].map(count), [1, 0, 0, 1, 3, 1, 0, 0, 0]);
  assert.deepEqual(change(SETTINGS.z4, [0, 1], 3), [0, 3]);
});

test("cosets: normaliser, centraliser, classes, normal closure and the test on generators", () => {
  for (const g of [S3, D4, Q8, A4, S4]) {
    assert.equal(classes(g).flat().length, size(g));
    for (const h of subgroups(g)) {
      const [n, c] = [normaliser(g, h), centraliser(g, h)];
      assert.ok(isSubgroup(g, n) && isSubgroup(g, c) && h.every((x) => n.includes(x)) && c.every((x) => n.includes(x)));
      assert.equal(n.length === size(g), isNormal(g, h));
      const k = closure(g, h);
      assert.ok(isNormal(g, k));
      for (const m of subgroups(g)) if (isNormal(g, m) && h.every((x) => m.includes(x))) assert.ok(k.every((x) => m.includes(x)));
    }
  }
  const [t, s] = [[at(S4, "(1 2)"), at(S4, "(1 2 3 4)")], [at(S4, "(1 2)(3 4)"), at(S4, "(1 3)(2 4)")]];
  assert.deepEqual([checks(S4, t, s).of.length, checks(S4, t, s).out.length], [4, 0]);
  assert.equal(checks(D4, [1, 4], [4]).out.length, 1);
  assert.deepEqual(classes(S4).map((c) => c.length), [1, 3, 6, 6, 8]);
  assert.deepEqual(image(D4, 1, [0, 4]), [0, 6]);
});

test("cosets: remainders, powers, rounds and shuffles", () => {
  for (let m = 2; m < 10; m++)
    for (let n = 2; n < 10; n++) {
      let pairs = 0;
      for (let a = 0; a < m; a++)
        for (let b = 0; b < n; b++) {
          const x = solve(m, n, a, b);
          assert.equal(x !== undefined, (a - b) % gcd(m, n) === 0);
          if (x !== undefined) pairs++;
        }
      assert.equal(pairs, lcm(m, n));
    }
  for (let m = 3; m < 38; m++)
    for (let a = 1; a < 31; a++) {
      const w = walk(a, m);
      assert.equal((a * w.at(-1)!) % m === 1, gcd(a, m) === 1);
      if (gcd(a, m) > 1) continue;
      const r = rounds(a, m);
      assert.ok(r.every((x) => x.length === w.length));
      assert.equal(r.length * w.length, units(m).length);
      assert.equal(power(a, w.length, m), 1);
    }
  assert.deepEqual([power(2, 90, 91), power(2, 340, 341), power(3, 340, 341), least(341), least(53)], [64, 1, 56, 11, 53]);
  for (const [n, k] of [[52, 8], [54, 52], [8, 3]]) {
    let [p, i] = [shuffled(Array.from({ length: n }, (_, x) => x)), 1];
    while (p.some((c, x) => c !== x)) {
      assert.equal(p.indexOf(1), power(2, i, n - 1));
      [p, i] = [shuffled(p), i + 1];
    }
    assert.equal(i, k);
  }
});

const isGroup = (g: { t: number[][] }) => g.t.every((r, a) => r[0] === a && r.includes(0) && r.every((b, i) => g.t[b].every((v, c) => v === g.t[a][g.t[i][c]])));

test("products: groups that are put together are groups, and two of them have the sizes and orders that the readings name", () => {
  for (const g of [direct(S3, C(2)), MAPS, TRIPLES, quotient(direct(D4, C(4)), [0, 2 + 8 * 2], "D₄ ∘ C₄")]) {
    assert.ok(isGroup(g));
    assert.equal(new Set(g.names).size, size(g));
  }
  for (let n = 3; n < 10; n++)
    for (let m = 2; m < 7; m++)
      for (const t of actions(n, m)) {
        const g = twisted(n, m, t);
        if (n * m < 28) assert.ok(isGroup(g));
        // The three conditions for the centre, and the formula for the powers.
        for (const x of all(g)) {
          const [a, j] = [x % n, Math.floor(x / n)];
          assert.equal(commuting(g, x).length === size(g), (t * a) % n === a && powMod(t, j, n) === 1 % n);
        }
        assert.equal(centre(g).length === size(g), t === 1 % n);
      }
  const two = (t: number) => tally(twisted(8, 2, t)).find(([k]) => k === 2)![1];
  assert.deepEqual([3, 5, 7].map(two), [5, 3, 9]);
  assert.deepEqual(sameImage(7, actions(7, 3)), [[1], [2, 4]]);
  assert.deepEqual([powers(3, 8), powers(2, 7), actions(5, 4)], [[1, 3], [1, 2, 4], [1, 2, 3, 4]]);
  assert.deepEqual(classSizes(twisted(7, 3, 2)), [1, 3, 3, 7, 7]);
  assert.deepEqual([4, 2].map((t) => centre(twisted(5, 4, t)).length), [2, 1]);
});

test("products: central products, and the relations of the two groups with eight elements", () => {
  const join = (a: typeof D4, z: number, b: typeof D4, w: number) => quotient(direct(a, b), [0, z + size(a) * w], "");
  const [r2, m] = [at(D4, "r²"), at(Q8, "−1")];
  const [dc, qc, dd, qq, dq] = [join(D4, r2, C(4), 2), join(Q8, m, C(4), 2), join(D4, r2, D4, r2), join(Q8, m, Q8, m), join(D4, r2, Q8, m)];
  assert.deepEqual([dc, qc].map(tally), [[[1, 1], [2, 7], [4, 8]], [[1, 1], [2, 7], [4, 8]]]);
  assert.deepEqual([dd, qq, dq].map((g) => tally(g)[1][1]), [19, 19, 11]);
  for (const g of [dc, qc])
    for (const r of all(g))
      for (const t of all(g)) {
        const kind = relations(g, r, t);
        const made = generated(g, [r, t]);
        const twos = made.filter((x) => order(g, x) === 2).length;
        const abelian = g.t[r][t] === g.t[t][r];
        if (kind) assert.deepEqual([made.length, twos, abelian], [8, kind === "quaternion" ? 1 : 5, false]);
        // A quaternion group is found however its two generators are chosen.
        if (made.length === 8 && !abelian && twos === 1) assert.equal(kind, "quaternion");
      }
});

test("products: homomorphisms are counted as if one had tried all maps, and automorphisms of products", () => {
  const every = (l: typeof D4, g: typeof D4) => {
    let n = 0;
    const f = [0];
    const go = () => {
      const k = f.length;
      if (k === size(l)) return void n++;
      for (const v of all(g)) {
        f.push(v);
        if (all(l).slice(0, k + 1).every((a) => all(l).slice(0, k + 1).every((b) => l.t[a][b] > k || f[l.t[a][b]] === g.t[f[a]][f[b]]))) go();
        f.pop();
      }
    };
    go();
    return n;
  };
  for (const l of [C(2), C(3), C(4), direct(C(2), C(2)), clock(6), S3, D4, Q8])
    for (const g of [clock(6), S3, D4, Q8]) {
      const h = homs(l, g);
      assert.equal(h.length, every(l, g));
      for (const f of h) assert.ok(isNormal(l, kernel(f)));
    }
  assert.deepEqual([[2, 2], [2, 3], [4, 2], [3, 3]].map(([n, m]) => automorphisms(direct(C(n), C(m))).length), [6, 2, 8, 48]);
  assert.equal(homs(direct(C(4), C(2)), direct(C(4), C(2))).length, 32);
  // What the reader sends is a homomorphism, or none.
  for (const [n, m] of [[4, 2], [2, 3], [3, 3]]) {
    const p = direct(C(n), C(m));
    const found = all(p).flatMap((x) => all(p).filter((y) => sending(p, n, x, y))).length;
    assert.equal(found, homs(p, p).length);
  }
  // Only for groups with at most three elements and for V is every rearrangement an automorphism.
  const free = [C(2), C(3), C(4), direct(C(2), C(2)), clock(5), clock(6), S3].map((g) => automorphisms(g).length === factorial(size(g) - 1));
  assert.deepEqual(free, [true, true, false, true, false, false, false]);
  assert.equal(breaks(clock(5), [0, 2, 4, 1, 3]), null);
  assert.ok(breaks(clock(5), [0, 1, 2, 4, 3]));
});

test("products: complements and their classes, parts of an element, and the traces of a subgroup", () => {
  for (const g of [S3, D4, Q8, A4, S4, clock(12), direct(S3, C(2))])
    for (const n of subgroups(g).filter((h) => isNormal(g, h))) {
      const { good, classes: c } = candidates(g, n);
      assert.equal(c.flat().length, good.length);
      for (const k of c) assert.equal(k.length * n.filter((x) => k[0].every((y) => g.t[x][y] === g.t[y][x])).length, n.length);
      for (const h of good.slice(0, 2))
        for (const x of all(g)) {
          const [a, b] = split(g, n, h, x);
          assert.ok(n.includes(a) && h.includes(b) && g.t[a][b] === x);
        }
    }
  const v = subgroups(S4).find((h) => h.length === 4 && isNormal(S4, h))!;
  assert.deepEqual(candidates(S4, v).classes.map((c) => c.length), [4]);
  for (const [g, h, many] of [[C(2), C(4), 8], [C(3), C(3), 6], [S3, C(4), 0], [clock(6), clock(9), 20]] as const) {
    const p = direct(g, h);
    const every = subgroups(p);
    if (many) assert.equal(every.length, many);
    for (const l of every) {
      const { a, a0, b, b0 } = traces(l, size(g));
      assert.equal(a.length * b0.length, l.length);
      assert.equal(a.length * b0.length, b.length * a0.length);
      assert.ok(a0.every((x) => a.every((y) => a0.includes(conj(g, y, x)))) && b0.every((x) => b.includes(x)));
    }
  }
});

test("sections: the errors lie in A, satisfy their equation, and change as the reading says", () => {
  for (const k of ["z10", "z4", "maps"]) {
    const s = SETTINGS[k];
    const { g, h } = s;
    for (const p of choices(s).filter((q) => q.includes(0))) {
      const q = [...p].sort((a, b) => cosetsOf(s).findIndex((c) => c.includes(a)) - cosetsOf(s).findIndex((c) => c.includes(b)));
      const f = (a: number, b: number) => slip(s, q, a, b);
      for (const x of q)
        for (const y of q) {
          const [e, xy] = f(x, y);
          assert.ok(h.includes(e) && q.includes(xy) && g.t[e][xy] === g.t[x][y]);
          for (const z of q) assert.equal(g.t[conj(g, x, f(y, z)[0])][f(x, f(y, z)[1])[0]], g.t[e][f(xy, z)[0]]);
        }
    }
  }
  const s = SETTINGS.maps;
  assert.deepEqual([[8, 8], [8, 14], [14, 8], [14, 14]].map(([a, b]) => slip(s, s.points, a, b)[0]), [3, 1, 4, 6]);
});
