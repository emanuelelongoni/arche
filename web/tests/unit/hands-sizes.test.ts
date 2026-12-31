import assert from "node:assert/strict";
import { test } from "node:test";
import { after, back, before, number, spell, SIGNS, spot, type F } from "../../components/study/hands/set-size/fractions.ts";
import { far, path, SHAPES } from "../../components/study/hands/set-size/figures.ts";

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
