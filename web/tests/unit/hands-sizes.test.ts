import assert from "node:assert/strict";
import { test } from "node:test";
import { after, back, before, number, spell, SIGNS, spot, type F } from "../../components/study/hands/set-size/fractions.ts";
import { comers, SHOWN } from "../../components/study/hands/set-size/giving-way.ts";
import { far, path, SHAPES } from "../../components/study/hands/set-size/figures.ts";
import { bend, fields, height, LOW, unweave, weave } from "../../components/study/hands/set-size/weaving.ts";
import { club, common, steps } from "../../components/study/hands/set-size/clubs.ts";
import { FAMILIES, missed, PARTNERS, START } from "../../components/study/hands/set-size/missed.ts";
import { type H, plus, sign, value } from "../../components/study/hands/set-size/sums.ts";

test("the walk, the way back and the place in base two say the same", () => {
  let x: F = [1, 1];
  const seen = new Set<string>();
  for (let n = 1; n <= 3000; n++) {
    assert.equal(spot(x), BigInt(n));
    assert.ok(!seen.has(String(x)));
    seen.add(String(x));
    const y = after(x);
    assert.deepEqual(before(y), x);
    x = y;
  }
  assert.equal(spot([22, 7]), 519n);
  assert.equal(back([22, 7]).length, 10);
});

test("different texts have different places", () => {
  assert.equal(SIGNS.length, 32);
  assert.equal(new Set([...SIGNS].flatMap((a) => ["", ...SIGNS].map((b) => number(a + b)))).size, 32 * 33);
  assert.equal(number(""), 1n);
  assert.ok(spell("a b").every((w) => w.length === 5));
});

test("each figure lies in the unit disc, touches its edge, and holds its own disc", () => {
  for (const { name, r, p } of SHAPES) {
    if (!p) continue;
    const size = p.map(([a, b]) => Math.hypot(a, b));
    assert.ok(Math.abs(Math.max(...size) - 1) < 1e-12, name);
    const d = p.map((q, i) => far(q, p[(i + 1) % p.length]));
    assert.ok(Math.abs(Math.min(...d) - r) < 1e-12 && r > 0, name);
  }
  assert.ok(Math.abs(SHAPES[1].r - Math.SQRT1_2) < 1e-12);
  assert.ok(Math.abs(SHAPES[2].r - 0.5) < 1e-12);
  assert.match(path(0, 0.5, 100, 0, 0), /^M-50\.00 0\.00a50\.00/);
});

test("in the picture of the repairs only one choice is without a fault, and then the clash is at the edge", () => {
  const good = Array.from({ length: 2 ** (SHOWN - 1) }, (_, k) => Array.from({ length: SHOWN }, (_, x) => x === 0 || ((k >> (x - 1)) & 1) === 1)).filter((u) => Array.from({ length: SHOWN - 1 }, (_, y) => comers(u, y).length).every((n) => n === 1));
  assert.deepEqual(good, [Array.from({ length: SHOWN }, (_, x) => x % 2 === 0)]);
  assert.deepEqual(comers(good[0], SHOWN - 1), [SHOWN - 2, SHOWN]);
});

test("weaving, the fields of the board, and the heights", () => {
  assert.equal(weave(333, 142), "313432");
  assert.equal(weave(5, 90), "000950");
  for (let t = 0; t < 1e6; t += 997) assert.equal(+weave(...unweave(t)), t);
  for (const [x, y] of [[333, 142], [500, 500], [0, 999], [250, 610]])
    for (const f of fields(x, y)) {
      const t = +weave(f.p.from, f.q.from);
      assert.equal(Math.floor(t / 1e4), f.at);
      assert.ok(f.p.to <= 100 * f.p.d + 100 && f.p.from >= 100 * f.p.d);
    }
  assert.equal(height(100, LOW), 100);
  assert.ok(Math.abs(height(300 - bend(50), 50) - 300) < 1e-9);
});

test("two clubs agree up to the place where they part, and never again", () => {
  const all = Array.from({ length: 64 }, (_, i) => club(steps(64 + i)));
  for (const a of all)
    for (const b of all) {
      const k = a.findIndex((n, i) => n !== b[i]);
      assert.equal(common(a, b).length, k < 0 ? a.length : k);
    }
  assert.deepEqual(club(steps(20)), [1, 2, 5, 10, 20]);
});

test("the missed choice differs from everybody in the column of their own family", () => {
  const all = [START, START.map((r) => r.map(() => 0)), START.map((r, k) => r.map((_, i) => k % PARTNERS[i]))];
  for (const F of all) {
    const y = missed(F);
    F.forEach((r, k) => assert.notEqual(r[FAMILIES[k]], y[FAMILIES[k]]));
  }
});

test("sums go to sums, and the signs say the number", () => {
  const few = Array.from({ length: 81 }, (_, i): H => [(i % 9) - 4, Math.floor(i / 9) - 4]);
  for (const p of few) for (const q of few) assert.ok(Math.abs(value(plus(p, q)) - value(p) - value(q)) < 1e-12);
  assert.equal(new Set(few.map((h) => value(h).toFixed(9))).size, 81);
  assert.deepEqual(few.slice(0, 1).map(sign), ["−2 − 2√2"]);
  assert.equal(sign([3, -1]), "1½ − ½√2");
  assert.equal(sign([1, 2]), "½ + √2");
  assert.equal(sign([0, 3]), "1½√2");
  assert.equal(sign([0, 0]), "0");
});
