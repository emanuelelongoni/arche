import assert from "node:assert/strict";
import test from "node:test";
import { gcd, lcm, mod, upTo } from "../../components/study/hands/ring-quotient/integers.ts";
import { lap, period, REACH, spin, turns, type Pair } from "../../components/study/hands/mod-first/acts.ts";
import { det, onCoins, onLine, patterns, payable, room, shorter } from "../../components/study/hands/mod-free/free.ts";
import { decide, hits, loops, over1, passes, pieces, piled, ratio, whirls, WIRES, type Wire } from "../../components/study/hands/mod-seq/seq.ts";

const small = upTo(9).map((i) => i - 4);
const near = upTo(5).map((i) => i - 2);

test("what four rings reach from a pair, by trying scalars", () => {
  const span = upTo(41).map((i) => i - 20);
  for (const x of near)
    for (const y of near) {
      const got = REACH.map(() => new Set<string>());
      for (const a of span)
        for (const b of span) {
          got[0].add([a * x || 0, a * y || 0].join());
          got[1].add([a * x - b * y || 0, a * y + b * x || 0].join());
          got[2].add([a * x || 0, b * y || 0].join());
        }
      // Matrices reach in each place the same combinations of x and y.
      const c = new Set(span.flatMap((a) => span.map((b) => a * x + b * y)));
      for (const p of small)
        for (const q of small) {
          const w: Pair = [p, q];
          for (const i of [0, 1, 2]) assert.equal(REACH[i]([x, y], w), got[i].has(w.join()), `${i}: ${x},${y} to ${w}`);
          assert.equal(REACH[3]([x, y], w), c.has(p) && c.has(q));
        }
    }
  let v: Pair = [2, -1];
  for (let i = 0; i < 8; i++) v = spin(v);
  assert.deepEqual(v, [32, -16]);
});

test("quarter turns, walks, and pairs of walks on clocks", () => {
  assert.deepEqual(turns(5), [2, 3]);
  assert.deepEqual(turns(7), []);
  assert.equal(turns(65).length, 4);
  for (const n of upTo(25).slice(1))
    for (const x of upTo(n)) {
      const r = period(x, n);
      assert.equal(mod(r * x, n), 0);
      assert.equal(new Set(lap(x, n)).size, r);
    }
  for (const m of upTo(7).slice(2))
    for (const n of upTo(9).slice(2)) {
      let best = 0;
      for (const a of upTo(m)) for (const b of upTo(n)) best = Math.max(best, lcm(period(a, m), period(b, n)));
      assert.equal(best, lcm(m, n));
    }
});

test("the number of linear maps between two clocks", () => {
  for (const n of upTo(13).slice(1)) for (const m of upTo(25).slice(1)) assert.equal(upTo(m).filter((x) => mod(n * x, m) === 0).length, gcd(n, m));
});

test("two coins on one line: what they pay, and a second way to pay nothing", () => {
  for (const a of near) for (const b of near) for (const c of near) for (const d of near) {
    const [u, v]: Pair[] = [[a, b], [c, d]];
    if (det(u, v)) continue;
    const line = onLine(u, v);
    if (!line) { assert.ok(!a && !b && !c && !d); continue; }
    const { step: [x, y], zero: [p, q] } = line;
    assert.ok(p || q);
    assert.deepEqual([p * a + q * c || 0, p * b + q * d || 0], [0, 0]);
    for (const w of small.flatMap((i) => small.map((j): Pair => [i, j]))) assert.equal(payable(u, v, w), small.some((k) => k * x === w[0] && k * y === w[1]));
  }
});

test("which bills two coins pay, by trying", () => {
  const span = upTo(61).map((i) => i - 30);
  for (const a of near)
    for (const b of near)
      for (const c of near)
        for (const d of near) {
          const paid = new Set(span.flatMap((p) => span.map((q) => [p * a + q * c || 0, p * b + q * d || 0].join())));
          for (const x of near) for (const y of near) assert.equal(payable([a, b], [c, d], [x, y]), paid.has([x, y].join()), `${[a, b, c, d]}: ${[x, y]}`);
        }
  assert.equal(det([2, 1], [1, 1]), 1);
});

test("a map on two generators exists exactly if one number does it", () => {
  for (const a of upTo(9).slice(1))
    for (const b of upTo(9).slice(1))
      for (const u of upTo(31).map((i) => i - 15))
        for (const v of upTo(31).map((i) => i - 15)) {
          const g = gcd(a, b);
          const fit = upTo(61).map((i) => i - 30).filter((w) => (a / g) * w === u && (b / g) * w === v);
          assert.equal(onCoins(a, b, u, v), fit.length ? fit[0] : null);
        }
});

test("patterns of even and odd, and words of the hotel", () => {
  assert.equal(patterns([[1, 2, 3], [4, 5, 6], [7, 8, 9]]).length, 4);
  assert.equal(patterns([[1, 2, 3], [4, 5, 6], [7, 8, 8]]).length, 8);
  assert.equal(patterns([[2, 4, 0], [6, 2, 8]]).length, 1);
  const words = [""];
  for (let i = 0; i < words.length && words[i].length < 5; i++) for (const l of "stpq") words.push(l + words[i]);
  for (const w of words) {
    const s = shorter(w);
    for (const i of upTo(64)) assert.equal(room(w, i), s === null ? null : room(s, i), w);
    if (s !== null) assert.ok(upTo(64).some((i) => room(s, i) !== null));
  }
});

test("arrows on clocks, sections and maps of pairs", () => {
  for (const n of upTo(25).slice(1))
    for (const a of upTo(25)) {
      assert.equal(passes(n, a, 0).filter((h) => h.arrives).length, n / gcd(a, n));
      assert.equal(passes(n, 0, a).filter((h) => h.dies).length, gcd(a, n));
    }
  for (const m of upTo(7).slice(1))
    for (const n of upTo(9).slice(1)) {
      const g = gcd(m, n);
      assert.equal(over1(m, n).length, g === 1 ? 1 : 0);
      for (const r of upTo(m)) for (const s of upTo(n)) assert.equal(upTo(m * n).filter((h) => h % m === r && h % n === s).length, (r - s) % g ? 0 : g);
    }
  for (const n of upTo(7).slice(2))
    for (const a of upTo(n))
      for (const b of upTo(n))
        for (const c of upTo(n)) {
          const h = hits(n, a, b, c);
          const ends = gcd(a, n) * gcd(c, n);
          assert.equal(h.every((k) => k === 1), ends === 1);
          assert.ok(b ? h[0] <= ends : h[0] === ends);
        }
  assert.equal(ratio(6, -4), "−3/2");
  assert.equal(ratio(0, -4), "0");
});

test("the window: every tree decides the currents, and whirls pile up nowhere", () => {
  let trees = 0;
  for (const bits of upTo(4096)) {
    const left = WIRES.filter((_, i) => !(bits & (1 << i)));
    const whole = new Set(pieces(left)).size === 1;
    assert.ok(loops(left) >= 0);
    if (!whole || loops(left)) continue;
    trees++;
    const now = decide(WIRES.map((_, i) => (bits & (1 << i) ? (i % 5) - 1 : null)));
    assert.ok(now.every((x) => x !== null));
    for (const v of upTo(9)) assert.equal(piled(now as number[], v), 0);
  }
  assert.equal(trees, 192);
  for (const k of [[1, 1, 1, 1], [3, 1, -2, 4]]) for (const v of upTo(9)) assert.equal(piled(whirls(k), v), 0);
  assert.deepEqual(whirls([1, 1, 1, 1]).filter((x) => !x).length, 4);
  assert.equal(loops([[0, 1], [1, 2], [0, 2]] as Wire[], 3), 1);
});
