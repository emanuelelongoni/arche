import assert from "node:assert/strict";
import test from "node:test";
import { after, cycles, exchanged, factorial, gcd, inverse, inversions, laid, mixed, on, order, pieces, power, reached, renamed, same, shape, shuffle, upTo, written, type Perm } from "../../components/study/hands/grp-permutations/perm.ts";
import { ASKED, HOME, ROUND, away, dark, free, moved } from "../../components/study/hands/grp-permutations/board.ts";
import { EIGHT, GROUPS, SEVEN, affine, classOf, leak, stays } from "../../components/study/hands/grp-zoo/few.ts";
import { holds, named, orders, pairs as groupPairs, times } from "../../components/study/hands/grp-extensions/pairs.ts";
import { lengths, mean } from "../../components/study/hands/grp-extensions/roots.ts";
import { type Graph, closing, colours, degrees, greedy, kept as laysOn, line, match, missing, pairs, ring, strokes, symmetries, width } from "../../components/study/hands/comb-graphs/graph.ts";
import { FIRST, ROUND as CELLS, SECOND, START, colours as order4, moved as jumped, near, onwards } from "../../components/study/hands/comb-graphs/beads.ts";
import { COLS, HOLE, ROWS, steps, towards } from "../../components/study/hands/comb-heights/walk.ts";
import { ahead, catalan, fan, flipped, period, product, reflected, same as same2, sign, triangles, turned } from "../../components/study/hands/comb-paths/cuts.ts";
import { binom, fits, selections, weight, words, wrong } from "../../components/study/hands/comb-tally/count.ts";
import { PHI, PSI, WANTED, bell, built, die, fibonacci, glass, parts, pushed, rows, shown, times as multiplied } from "../../components/study/hands/comb-genfun/series.ts";
import { LINES, PRIMES, allowed, around, built as multiply, common, factors, index as indexIn, inside, need, orderOf, passing, powerOf, rooted, runs, split, tested, twos } from "../../components/study/hands/grp-classification/orders.ts";
import { SMALL, counted, nameOf, row, turned as extended } from "../../components/study/hands/grp-classification/small.ts";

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
        const g = groupPairs(n);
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

const every = (n: number): Graph[] => {
  const all = pairs(n);
  return upTo(2 ** all.length).map((k) => ({ n, l: all.filter((_, i) => (k >> i) & 1) }));
};

test("graphs: symmetries count the copies, and only 4 and 5 points have a graph like its complement", () => {
  // Eleven graphs with four points, as in the problem of the reading.
  const kinds = every(4).reduce<Graph[]>((o, g) => (o.some((h) => match(g, h)) ? o : [...o, g]), []);
  assert.equal(kinds.length, 11);
  assert.equal(kinds.reduce((s, g) => s + 24 / symmetries(g), 0), 64);
  assert.equal(symmetries(ring(5)), 10);
  assert.deepEqual([1, 2, 3, 4, 5].map((n) => every(n).some((g) => match(g, missing(g)))), [true, false, false, true, true]);
  for (const g of every(4)) for (const f of [match(g, g)!]) assert.ok(laysOn(g, g, f).every(Boolean));
});

test("graphs: pieces, cycles, strokes and colours agree with each other", () => {
  for (const g of every(5)) {
    const [c, d] = [pieces(g.n, g.l).length, degrees(g)];
    assert.equal(closing(g).filter(Boolean).length, g.l.length - g.n + c);
    assert.equal(closing({ n: g.n, l: [...g.l].reverse() }).filter(Boolean).length, g.l.length - g.n + c);
    // The strokes draw every line exactly once, and there are as few as the theorem says.
    const ss = strokes(g);
    const used = ss.flatMap((s) => s.slice(1).map((y, i) => line(s[i], y).join()));
    assert.deepEqual([...used].sort(), g.l.map((e) => e.join()).sort());
    assert.equal(ss.length, pieces(g.n, g.l).filter((p) => p.length > 1).reduce((s, p) => s + Math.max(1, p.filter((x) => d[x] % 2).length / 2), 0));
    const q = colours(g);
    const k = greedy(g, [4, 2, 0, 1, 3]);
    assert.ok(g.l.every(([a, b]) => k[a] !== k[b]) && Math.max(...k) >= q && Math.max(...k) <= Math.max(...d) + 1);
    assert.ok(all(5).some((o) => Math.max(...greedy(g, o)) === q));
  }
  assert.equal(width(ring(8)), 4);
});

test("knights: no move changes the order of the colours, and all other positions with this order are reached", () => {
  const key = (b: string[]) => b.map((x) => x || ".").join("");
  const seen = new Map([[key(START), START]]);
  for (const b of seen.values()) for (const c of CELLS) if (b[c]) for (const to of near(c)) if (!b[to]) {
    const next = jumped(b, c, to);
    if (!seen.has(key(next))) seen.set(key(next), next);
  }
  assert.equal(seen.size, 280);
  assert.ok([...seen.values()].every((b) => order4(b) === "wwbb"));
  assert.ok([...seen.values()].some(FIRST) && ![...seen.values()].some(SECOND));
  let b = START;
  for (let i = 0; i < 4; i++) b = onwards(b).at(-1)!;
  assert.ok(FIRST(b));
});

test("the yard: around every stone nothing is climbed, around the hole once", () => {
  for (let a = 0; a < COLS; a++)
    for (let b = 0; b < ROWS; b++) {
      const w = steps([[a, b], [a + 1, b], [a + 1, b + 1], [a, b + 1], [a, b]]).reduce((x, y) => x + y, 0);
      assert.equal(w, a === HOLE[0] && b === HOLE[1] ? 1 : 0);
    }
  assert.deepEqual(towards([[0, 0]], [2, 1]), [[0, 0], [1, 0], [2, 0], [2, 1]]);
});

test("products: every way to cut is reached by exchanging diagonals, and turning keeps the triangles", () => {
  for (const n of [3, 4, 5, 6, 7]) {
    const ways = new Map([[fan(n).join(" "), fan(n)]]);
    for (const c of ways.values()) for (const d of c) {
      const e = flipped(c, n, d);
      assert.ok(same2(flipped(e, n, e.find((x) => !c.some((y) => y.join() === x.join()))!), c));
      if (!ways.has(e.join(" "))) ways.set(e.join(" "), e);
    }
    assert.equal(ways.size, catalan(n - 1));
    assert.equal(new Set([...ways.values()].map((c) => product(c, n))).size, ways.size);
    // The rounds have the lengths of the periods.
    const rounds = [...ways.values()].reduce((s, c) => s + 1 / period(c, n), 0);
    assert.equal(Math.round(rounds * 1e6) / 1e6, { 3: 1, 4: 1, 5: 4, 6: 6, 7: 19 }[n]);
    for (const c of ways.values()) assert.equal(triangles(turned(c, n), n).length, n - 1);
  }
  assert.equal(product([[0, 2], [2, 4]], 4), "(ab)(cd)");
});

test("brackets: reflecting the beginning matches the unbalanced sequences with those that have one more pair of opening ones", () => {
  const bs = upTo(256).map((k) => upTo(8).map((i) => ((k >> i) & 1 ? 1 : -1)));
  const total = (b: number[]) => b.reduce((x, y) => x + y, 0);
  const wrong = bs.filter((b) => total(b) === 0 && ahead(b, -1));
  const image = wrong.map((b) => reflected(b, ahead(b, -1)));
  assert.equal(wrong.length, 56);
  assert.equal(new Set(image.map(sign)).size, bs.filter((b) => total(b) === 2).length);
  image.forEach((c, i) => assert.deepEqual(reflected(c, ahead(c, 1)), wrong[i]));
  assert.equal(bs.filter((b) => total(b) === 0).length - wrong.length, catalan(4));
});

test("counting: selections, words, weights, round tables and hats", () => {
  for (const n of [1, 2, 3, 4])
    for (const k of [1, 2, 3]) {
      assert.equal(selections(n, k, true).length, binom(n + k - 1, k));
      assert.equal(selections(n, k, true).flat().length, n ** k);
      assert.equal(selections(n, k, false).length, binom(n, k));
      for (const s of selections(n, k, true)) assert.equal(s.length, words([..."abcd"].map((x) => [...s[0]].filter((y) => x === y).length)));
    }
  // Stopped after S_r, an element of d ≥ 1 sets is counted (−1)^r · C(d − 1, r) times, and an element outside once.
  for (const r of [0, 1, 2, 3]) {
    assert.equal(weight(0, r), 1);
    for (const d of [1, 2, 3, 4]) assert.equal(weight(d, r), (r % 2 ? -1 : 1) * binom(d - 1, r) + 0);
  }
  for (const at of all(5)) {
    const f = fits(at).map((x) => x.length);
    assert.equal(f.reduce((a, b) => a + b), 5);
    if (!f[0]) assert.ok(Math.max(...f) > 1);
  }
  for (const n of [1, 2, 3, 4, 5, 6]) assert.equal(wrong(n), all(n).filter((p) => p.every((x, i) => x !== i)).length);
});

test("series: dice, coins, recurrences and tables", () => {
  assert.deepEqual(multiplied(die([1, 2, 2, 3, 3, 4]), die([1, 3, 4, 5, 6, 8])), WANTED);
  // Of all ways to share out the eight factors three give two dice: the ordinary ones, and the strange ones in either order.
  const good = upTo(81).map((k) => [0, 1, 2, 3].map((i) => Math.floor(k / 3 ** i) % 3)).filter((k) => [k, k.map((x) => 2 - x)].map(built).every((p) => p.every((c) => c >= 0) && !p[0] && p.reduce((a, b) => a + b) === 6));
  assert.deepEqual(good, [[1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 2]]);
  assert.deepEqual(rows([1, 2], 6), [1, 1, 2, 3, 5, 8, 13]);
  const A = rows([1, 3], 12);
  assert.deepEqual(multiplied([1, -1, 0, -1], A).slice(0, 13), [1, ...Array(12).fill(0)]);
  for (const [a, b] of [[0, 1], [3, -1], [-5, 4]]) {
    const [u, v] = parts(a, b);
    fibonacci(a, b, 12).forEach((x, n) => assert.ok(Math.abs(u * PHI ** n + v * PSI ** n - x) < 1e-9));
  }
  assert.deepEqual(pushed(0, 2, 1, 4), [0, 1, 3, 7, 15]);
  assert.ok(Math.abs(glass(0.5, 8) - (1.5 ** 8 - 1) / 0.5) < 1e-9 && glass(0, 8) === 8);
  assert.deepEqual([0, 1, 2, 3, 4, 5].map(bell), [1, 1, 2, 5, 15, 52]);
  assert.equal(shown([0, -1, 2, 0, 1]), "−X + 2X² + X⁴");
});

test("orders: one group exactly if there is no square and no line, and that is a condition on the common divisor with φ(n)", () => {
  for (let bits = 0; bits < 3 ** 6; bits++) {
    const e = PRIMES.map((_, i) => (i < 6 ? Math.floor(bits / 3 ** i) % 3 : 0));
    const { n, phi, squares, lines, free } = multiply(e);
    assert.equal(common(n, phi) === 1n, !squares.length && !lines.length);
    for (const q of free) assert.ok(!lines.length === !multiply(e.map((x, i) => (PRIMES[i] === q ? 1 : x))).lines.length);
  }
  for (const [p, q] of LINES) assert.equal(orderOf(rooted(p, q), q), p);
});

test("the circle of residues: the powers of t are the corners of a polygon", () => {
  for (const l of [5, 7, 11, 13, 17, 29]) {
    const ring = around(l);
    assert.equal(new Set(ring).size, l - 1);
    for (const t of ring) {
      const d = orderOf(t, l);
      const step = ring.indexOf(t);
      for (let k = 0; k < d; k++) assert.equal(ring.indexOf(powerOf(t, k, l)), (k * step) % (l - 1));
    }
    assert.equal(ring.filter((t) => powerOf(t, 4, l) === 1).length, l % 4 === 1 ? 4 : 2);
  }
});

test("two parts: for odd m they fill the group, and every element is a sum in one way", () => {
  for (let m = 2; m < 8; m++) for (let does = 0; does < 4; does++) {
    const { f, plus, minus, both, sum } = split(m, does);
    for (const v of twos(m)) assert.deepEqual(f(f(v)), v);
    if (m % 2) assert.ok(both.length === 1 && plus.length * minus.length === m * m && twos(m).every(sum));
  }
  assert.equal(split(4, 2).sum([1, 0]), null);
});

test("two runs: the known numbers of groups of order p²q", () => {
  const known: Record<number, number> = { 12: 5, 18: 5, 20: 5, 28: 4, 44: 4, 45: 2, 50: 5, 52: 5, 63: 4, 75: 3, 98: 5, 99: 2, 117: 4, 147: 6, 175: 2, 245: 2 };
  for (const p of [2, 3, 5, 7]) for (const q of [2, 3, 5, 7, 11, 13]) {
    if (p === q) continue;
    const found = runs(p, q).reduce((t, r) => t + r.groups, -2);
    if (known[p * p * q]) assert.equal(found, known[p * p * q]);
  }
});

test("small groups: they are groups, no two agree in all, and up to fifteen the orders are enough", () => {
  for (const [n, list] of Object.entries(SMALL)) {
    for (const [name, { n: size, times: by }] of list) {
      assert.equal(size, Number(n));
      for (const a of upTo(size)) for (const b of upTo(size)) for (const c of upTo(size)) if (by(by(a, b), c) !== by(a, by(b, c))) assert.fail(name);
      for (const a of upTo(size)) assert.equal(new Set(upTo(size).map((b) => by(a, b))).size, size);
    }
    const seen = list.map(([, g]) => counted(g));
    const all = seen.map((c) => `${row(c)} ${c.squares} ${c.pairs}`);
    assert.equal(new Set(all).size, list.length);
    const pairsAlike = seen.flatMap((c, i) => seen.slice(i + 1).filter((d) => row(c) === row(d))).length;
    assert.equal(pairsAlike, n === "16" ? 7 : 0);
  }
  assert.deepEqual([nameOf(extended(6, 2, 5, 3)), nameOf(extended(4, 2, 1, 2)), nameOf(extended(4, 2, 3, 2))], ["Dic₃", "C₄ × C₂", "Q₈"]);
});

test("simple orders: eight pass up to two hundred, and room or index excludes 56, 105, 120, 132, but not 60 and 168", () => {
  assert.deepEqual(passing(200), [56, 60, 105, 120, 132, 144, 168, 180]);
  assert.deepEqual(tested(72), { test: 4, p: 3, ks: [4] });
  const open = (n: number) =>
    factors(n)
      .map(([p, a]) => allowed(n, p, a).filter((k) => inside(n, k)).map((k) => ({ k, need: need(p, a, k) })))
      .reduce<{ k: number; need: number }[][]>((t, ks) => t.flatMap((x) => ks.map((k) => [...x, k])), [[]])
      .filter((x) => x.reduce((t, y) => t + y.need, 0) < n && !x.some(({ k }) => indexIn(n, k) > 1 && indexIn(n, k) < k)).length;
  assert.deepEqual(passing(200).map((n) => open(n) > 0), [false, true, false, false, false, true, true, true]);
  assert.equal(open(360) > 0, true);
});
