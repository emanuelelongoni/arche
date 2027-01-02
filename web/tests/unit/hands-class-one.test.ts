import assert from "node:assert/strict";
import { test } from "node:test";
import { fourthPowers, PLACES } from "../../components/study/hands/nt-class-one/cubic.ts";
import { cubeRoot, digits, forms, j, PRIMES, type Form } from "../../components/study/hands/nt-class-one/shapes-of.ts";

const shown = (f: Form) => j(f).map((v) => `${digits(v).whole}.${digits(v).rest}`.replaceAll("\u2009", ""));

test("the shapes: exactly the pairs of the definition, and one shape for the primes of the theorem only", () => {
  for (const p of PRIMES) {
    // Every form of the discriminant with small coefficients, reduced by steps, must end at one in the list.
    const list = new Set(forms(p).map(String));
    const met = new Set<string>();
    for (let b = -41; b <= 41; b += 2)
      for (let a = 1; a <= 60; a++) {
        if ((b * b + p) % (4 * a)) continue;
        let [x, y, z] = [a, b, (b * b + p) / (4 * a)];
        for (;;) {
          const k = Math.floor((x - y) / (2 * x));
          [y, z] = [y + 2 * k * x, x * k * k + y * k + z];
          if (x > z) [x, y, z] = [z, -y, x];
          else break;
        }
        if (x === z && y < 0) y = -y;
        met.add(String([x, y, z]));
      }
    assert.deepEqual([...met].sort(), [...list].sort(), `p = ${p}`);
  }
  assert.deepEqual(PRIMES.filter((p) => forms(p).length === 1), [3, 7, 11, 19, 43, 67, 163]);
});

test("j: known values, and the sum over the three shapes for 23 is an integer", () => {
  assert.deepEqual(shown([1, 0, 1]), ["1728.000", "0.000"]);
  assert.deepEqual(shown([1, 0, 4]), ["287496.000", "0.000"]);
  assert.deepEqual(shown([1, 1, 1]), ["0.000", "0.000"]);
  assert.deepEqual(shown([1, 1, 41]), ["−262537412640768000.000", "0.000"]);
  // The class polynomial of -23 has the coefficient 3491750 at X².
  const sum = forms(23).reduce((s, f) => s + j(f)[0], 0n);
  assert.equal(digits(sum).whole.replaceAll("\u2009", ""), "−3491750");
  assert.equal(digits(sum).rest, "000");
});

test("no j is shown as an integer where there are several shapes", () => {
  for (const p of PRIMES) {
    const all = forms(p);
    if (all.length > 1) for (const f of all) {
      const [re, im] = j(f).map(digits);
      assert.ok(re.rest !== "000" || !im.zero, `p = ${p}, ${f}`);
    }
  }
});

test("the places: all integer points in the drawing, with their numbers", () => {
  const hits = [];
  for (let a = -6; a <= 6; a++) for (let b = -8; b <= 64; b++) if (fourthPowers(a, b).sum === 0) hits.push(`${a} ${b}`);
  assert.deepEqual(hits.sort(), PLACES.map((o) => `${o.a} ${o.b}`).sort());
  for (const o of PLACES) {
    assert.equal(fourthPowers(o.a, o.b).pairs, -o.gamma || 0);
    if (o.p) assert.equal(cubeRoot(j(forms(o.p)[0])[0]), BigInt(o.gamma));
  }
  assert.equal(fourthPowers(6, 11).sum, 2);
});

test("fourth powers, for a cubic whose roots are known", () => {
  // (X - 1)²(X - 2) = X³ - 4X² + 5X - 2, with the fourth powers 1, 1, 16.
  assert.deepEqual(fourthPowers(4, 5), { sum: 18, pairs: 33 });
});
