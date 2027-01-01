import assert from "node:assert/strict";
import test from "node:test";
import { DUSTS, exactly, left, part, readout } from "../../components/study/hands/ana-length/dusts.ts";
import { averages, hump, more, partial, plainly, powers, signed, two } from "../../components/study/hands/ana-tauberian/values.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`);

test("the sticks, the cuts and the dust", () => {
  const [dust, thirds] = DUSTS;
  for (let n = 0; n <= 7; n++) {
    near(part(dust, n), 1 / (1 + 2 ** -n));
    near(dust.stick(n), 2 * dust.stick(n + 1) + dust.cut(n + 1));
    near(thirds.stick(n), 2 * thirds.stick(n + 1) + thirds.cut(n + 1));
    const sticks = left(dust, 0, n);
    assert.equal(sticks.length, 2 ** n);
    // Exactly: the page writes these sums without rounding.
    const rest = sticks.reduce((s, [a, b]) => s + b - a, 0);
    assert.equal(rest, 0.5 + 2 ** -(n + 1));
    assert.equal(rest + sticks.slice(1).reduce((s, [a], i) => s + a - sticks[i][1], 0), 1);
    for (let i = 1; i < sticks.length; i++) assert.ok(sticks[i][0] > sticks[i - 1][1]);
  }
});

test("what is written about a stick is exact, or it says about", () => {
  const value = (t: string) => t.split("/").map(Number).reduce((p, q) => p / q);
  for (const d of DUSTS)
    for (let n = 0; n <= 12; n++) {
      const { stick, cut, dust } = exactly(d, n);
      near(stick[0] / stick[1], d.stick(n), 1e-15);
      near(cut[0] / cut[1], d.cut(n + 1) / d.stick(n), 1e-12);
      near(dust[0] / dust[1], part(d, n), 1e-12);
      const say = readout(d, n);
      // The written length times the number of sticks is what the whole stage measures.
      const stage = d.total ? 0.5 + 2 ** -(n + 1) : (2 / 3) ** n;
      near(value(say.stick.split(",")[0]) * 2 ** n, stage, 1e-15);
      for (const [text, exact] of [[say.stick, stick], [say.cut, cut], [say.dust, dust]] as [string, [number, number]][]) {
        const m = text.match(/that is (about )?([\d.]+)( per cent)?/);
        if (!m) continue;
        const v = (exact[0] / exact[1]) * (m[3] ? 100 : 1);
        const places = m[2].split(".")[1].length;
        near(Number(m[2]), v, 0.5001 * 10 ** -places);
        assert.equal(!m[1], Math.abs(Number(m[2]) - v) < 1e-12, text);
      }
    }
  assert.equal(readout(DUSTS[0], 7).stick, "129/32768, that is about 0.00394");
  assert.equal(readout(DUSTS[1], 1).stick, "1/3, that is about 0.3333");
});

test("eight digits: one more, read in two ways", () => {
  for (let v = 0; v < 256; v++) {
    const bits = Array.from({ length: 8 }, (_, k) => Math.floor(v / 2 ** k) % 2 === 1);
    assert.equal(plainly(bits), v);
    assert.equal(signed(more(bits)), signed(bits) === 127 ? -128 : signed(bits) + 1);
  }
  assert.equal(signed(Array(8).fill(true)), -1);
});

test("three methods for a geometric sum", () => {
  for (const z of [-5, -2, -1, -0.5, 0.5]) {
    const goal = 1 / (1 - z);
    let sum = 0;
    for (let n = 1; n <= 12; n++) {
      sum += partial(z, n - 1);
      near(averages(z, n), sum / n, 1e-6);
    }
    near(hump(z, 60), goal, 1e-9);
    let [direct, weight] = [0, Math.exp(-2)];
    for (let n = 0; n < 80; n++, weight *= 2 / n) direct += weight * partial(z, n);
    near(hump(z, 2), direct, 1e-9);
    if (z >= -1) near(averages(z, 1e6), goal, 1e-5);
  }
  assert.equal(powers(-2, 0.5), null);
  near(powers(-2, 0.25) ?? 0, 2 / 3);
});

test("two weights made to measure fit one series", () => {
  for (const z of [2, -2, 3, -1]) {
    for (let n = 0; n < 8; n++) near(two(z, z / (z - 1), n), 1 / (1 - z));
    assert.ok(Math.abs(two(z, 1, 20) - 1 / (1 - z)) > 0.4);
  }
});
