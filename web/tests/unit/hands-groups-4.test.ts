import assert from "node:assert/strict";
import test from "node:test";
import { after, cycles, exchanged, factorial, gcd, inverse, inversions, laid, mixed, on, order, pieces, power, reached, renamed, same, shape, shuffle, upTo, written, type Perm } from "../../components/study/hands/grp-permutations/perm.ts";
import { ASKED, HOME, ROUND, away, dark, free, moved } from "../../components/study/hands/grp-permutations/board.ts";
import { EIGHT, GROUPS, SEVEN, affine, classOf, leak, stays } from "../../components/study/hands/grp-zoo/few.ts";
import { holds, named, orders, pairs, times } from "../../components/study/hands/grp-extensions/pairs.ts";
import { lengths, mean } from "../../components/study/hands/grp-extensions/roots.ts";

const all = (n: number): Perm[] => (n ? all(n - 1).flatMap((p) => upTo(n).map((i) => [...p.slice(0, i), n - 1, ...p.slice(i)])) : [[]]);

test("permutations: cycles, order, renaming and exchanges agree with the definitions", () => {
  assert.equal(all(5).length, 120);
  for (const p of all(5)) {
    assert.ok(same(after(p, inverse(p)), upTo(5)));
    for (const c of cycles(p)) c.forEach((x, i) => assert.equal(p[x], c[(i + 1) % c.length]));
    assert.equal(cycles(p).flat().length, 5);
    let m = 1;
    while (!same(power(p, m), upTo(5))) m++;
    assert.equal(order(p), m);
    // An exchange changes the number of cycles by one, and the number of crossings by an odd number.
    for (let b = 1; b < 5; b++)
      for (let a = 0; a < b; a++) {
        const q = exchanged(p, a, b);
        assert.ok(same(q, after(p, exchanged(upTo(5), a, b))));
        assert.equal(Math.abs(cycles(q).length - cycles(p).length), 1);
        assert.equal(Math.abs(inversions(q).length - inversions(p).length) % 2, 1);
        assert.equal((inversions(p).length + 5 - cycles(p).length) % 2, 0);
      }
    // The powers of a circle fall apart by the greatest common divisor.
    for (let m = 1; m < 7; m++) assert.deepEqual(shape(power(p, m)), shape(p).flatMap((l) => Array(gcd(l, m)).fill(l / gcd(l, m))).sort((a, b) => b - a));
  }
  assert.equal(written([0, 2, 1]), "(1\u00a02)");
});

test("the shuffle: eight for 52, fifty-two for 54, and upside down on the way", () => {
  assert.deepEqual([8, 10, 32, 52, 54].map((n) => order(shuffle(n))), [3, 6, 5, 8, 52]);
  const half = power(shuffle(54), 26);
  assert.ok(half.slice(1, 53).every((y, i) => y === 52 - i));
  // 36 renamings leave the shuffle of eight cards as it is.
  assert.equal(all(8).filter((r) => same(after(r, shuffle(8)), after(shuffle(8), r))).length, 36);
  assert.equal(written(renamed([6, 0, 1, 3, 2, 5, 4, 7], shuffle(8))), "(0\u00a01\u00a02)(3\u00a04\u00a05)");
});

test("chairs: all seatings exactly if the distance and the number have no common divisor, and the pattern is kept", () => {
  for (let n = 3; n <= 6; n++)
    for (let b = 1; b < n; b++)
      for (let a = 0; a < b; a++) {
        const onward = (s: Perm) => s.map((_, i) => s[(i + n - 1) % n]);
        const seats = reached(upTo(n), [onward, (x) => exchanged(x, a, b)], (x) => x.join());
        const d = gcd(b - a, n);
        assert.equal(seats.length === factorial(n), d === 1);
        for (const s of seats) for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) if ((x - y) % d === 0) assert.equal((s.indexOf(x) - s.indexOf(y)) % d === 0, true);
      }
});

test("lines: the pieces multiply", () => {
  const lines = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];
  for (let bits = 0; bits < 64; bits++) {
    const l = lines.filter((_, i) => (bits >> i) & 1);
    const seats = reached(upTo(4), l.map(([a, b]) => (x: Perm) => exchanged(x, a, b)), (x) => x.join());
    assert.equal(seats.length, pieces(4, l).reduce((t, p) => t * factorial(p.length), 1));
  }
});

test("the board: the colour of the empty cell and the exchanges that are missing change together", () => {
  let b = ASKED;
  for (let i = 0, x = 7; i < 500; i++) {
    x = (x * 48271) % 2147483647;
    const can = upTo(16).filter((j) => free(b, j));
    b = moved(b, can[x % can.length]);
    assert.equal(away(b) % 2 === 1, dark(b.indexOf(0)));
  }
  assert.deepEqual([away(HOME), away(ASKED), away(ROUND)], [0, 1, 2]);
});

test("circles in a field: they stay inside and do not overlap", () => {
  let x = 5;
  for (let i = 0; i < 300; i++) {
    const n = i % 2 ? 100 : 1 + (i % 8);
    const [W, H, gap, pad] = n > 8 ? [900, 470, 40, 14] : [460, 200, 60, 26];
    const { rings, k } = laid(cycles(mixed(n, () => (x = (x * 48271) % 2147483647) / 2147483647)), W, H, gap, pad);
    assert.equal(rings.flatMap((g) => g.points).length, n);
    assert.ok(k > 0.3, `${n} ${k}`);
    for (const g of rings) {
      assert.ok(g.x - g.r > 0 && g.x + g.r < W && g.y - g.r > 0 && g.y + g.r < H);
      for (const h of rings) if (g !== h) assert.ok(Math.hypot(g.x - h.x, g.y - h.y) >= g.r + h.r + pad * k, `${n}`);
      assert.equal(on(g, 0).length, 2);
    }
  }
});

test("maps x to cx + k: the classes, the point that stays", () => {
  for (const [p, H] of [[5, [1, 2, 3, 4]], [7, [1, 2, 4]], [7, [1, 6]], [7, [1, 2, 3, 4, 5, 6]]] as [number, number[]][]) {
    const group = H.flatMap((c) => upTo(p).map((k) => [c, k]));
    for (const [c, k] of group) {
      const f = affine(p, c, k);
      const by = new Set(group.map(([a, b]) => renamed(affine(p, a, b), f).join()));
      assert.deepEqual([...by].sort(), classOf(p, H, c, k).map(([a, b]) => affine(p, a, b).join()).sort());
      if (c > 1) assert.deepEqual(upTo(p).filter((x) => f[x] === x), [stays(p, c, k)]);
    }
  }
});

test("unions of classes: sizes, and which are subgroups", () => {
  const sizes = Object.fromEntries(Object.entries(GROUPS).map(([k, g]) => [k, g().classes.map((c) => c.length)]));
  assert.deepEqual(sizes, { s5: [1, 10, 15, 20, 20, 24, 30], a5: [1, 12, 12, 15, 20], f20: [1, 4, 5, 5, 5], psl: [1, 21, 24, 24, 42, 56] });
  const normal = (k: keyof typeof GROUPS) => {
    const g = GROUPS[k]();
    const n = g.classes.length - 1;
    return upTo(2 ** n).flatMap((bits) => {
      const set = new Set([0, ...upTo(n).filter((i) => (bits >> i) & 1).map((i) => i + 1)]);
      return leak(g, set) ? [] : [[...set].reduce((t, i) => t + g.classes[i].length, 0)];
    }).sort((a, b) => a - b);
  };
  assert.deepEqual([normal("s5"), normal("a5"), normal("f20"), normal("psl")], [[1, 60, 120], [1, 60], [1, 5, 10, 20], [1, 168]]);
});

test("two models: the same relations, and a word has one order in both", () => {
  for (const { t, m, w } of [EIGHT, SEVEN]) {
    const id = t.map((_, i) => i);
    assert.ok([power(t, 7), power(m, 3), power(w, 2), power(after(w, m), 2), power(after(t, w), 3)].every((x) => same(x, id)));
    assert.ok(same(after(after(m, t), inverse(m)), power(t, 2)));
  }
  const both = reached([upTo(8), upTo(7)] as Perm[], Object.keys(EIGHT).map((l) => ([p, q]: Perm[]) => [after(EIGHT[l], p), after(SEVEN[l], q)]), (x) => x.join("|"));
  assert.equal(both.length, 168);
  assert.ok(both.every(([p, q]) => order(p) === order(q)));
});

test("tables of pairs: a group exactly if the equation holds, and its name", () => {
  for (let n = 1; n <= 6; n++)
    for (const sign of [true, false])
      for (let m = 0; m < n; m++) {
        const r = { n, sign, m };
        const g = pairs(n);
        const good = g.every((x) => g.every((y) => g.every((z) => times(r, times(r, x, y), z).join() === times(r, x, times(r, y, z)).join())));
        assert.equal(holds(r), good);
        if (good) assert.equal([...orders(r).values()].reduce((a, b) => a + b), 2 * n);
      }
  assert.equal(named({ n: 4, sign: true, m: 2 }), "the quaternion group");
  assert.deepEqual([...orders({ n: 4, sign: true, m: 2 })], [[1, 1], [2, 1], [4, 6]]);
  assert.match(named({ n: 3, sign: false, m: 1 }), /cyclic/);
  assert.match(named({ n: 2, sign: false, m: 0 }), /both places/);
});

test("averages of roots of unity: the product of the lengths is below 1 unless all are equal or the average is 0", () => {
  for (let n = 1; n <= 12; n++)
    for (let a = 0; a < n; a++)
      for (let b = a; b < n; b++)
        for (let c = b; c < n; c++) {
          const product = lengths(n, [a, b, c]).reduce((x, y) => x * y, 1);
          const [x, y] = mean(n, [a, b, c]);
          if (a === c) assert.ok(Math.abs(product - 1) < 1e-9);
          else if (Math.hypot(x, y) > 1e-9) assert.ok(product < 0.999);
        }
});
