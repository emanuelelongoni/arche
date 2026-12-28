import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import test from "node:test";
import { parse } from "yaml";
import { isProduct, who } from "../../components/study/hands/cat-products/arrows.ts";
import { GIVEN, N, above, at, drawn, fixed, ownInProof, steepest, verdict, walk } from "../../components/study/hands/ana-contract/own.ts";
import { firstLost, rests, type BenchView } from "../../lib/bench.ts";

const PAGES = path.join(import.meta.dirname, "../../../library/pages");

test("a proof on the bench: some line falls with each condition, and that line rests on it", () => {
  for (const f of readdirSync(PAGES).filter((x) => x.endsWith(".bench.yaml"))) {
    const b: BenchView = parse(readFileSync(path.join(PAGES, f), "utf8"));
    for (const c of b.conditions) {
      const n = firstLost(b, b.without[c.id]);
      assert.ok(n > 0 && rests(b, n).has(c.id), `${f}: ${c.id}`);
    }
  }
});

test("the curves to begin with: a contraction, another, and none", () => {
  const [line, cos, parabola] = GIVEN;
  assert.ok(Math.abs(steepest(line).q - 0.5) < 1e-9 && Math.abs(fixed(line) - 0.5) < 1e-9);
  // The steepest place of the cosine from 0 to 1 is at the right edge, where the slope is sin 1.
  assert.ok(Math.abs(steepest(cos).q - Math.sin(1)) < 0.003 && steepest(cos).x > 0.99);
  assert.ok(Math.abs(fixed(cos) - 0.739085) < 1e-4);
  assert.deepEqual([line, cos, parabola].map((c) => verdict(steepest(c).q)), ["yes", "yes", "no"]);
});

test("the factor that is named serves for every pair, and the walk keeps to what the proof allows", () => {
  for (const c of GIVEN.slice(0, 2)) {
    const q = above(steepest(c).q);
    for (let i = 0; i <= 60; i++) for (let j = 0; j < i; j++) assert.ok(Math.abs(at(c, i / 60) - at(c, j / 60)) <= (q * (i - j)) / 60 + 1e-12);
    const w = walk((x) => at(c, x), 0.06, 12);
    const first = Math.abs(w[1] - w[0]);
    for (let n = 0; n < 12; n++) {
      assert.ok(Math.abs(w[n + 1] - w[n]) <= q ** n * first + 1e-12);
      assert.ok(Math.abs(w[n] - fixed(c)) <= (q ** n * first) / (1 - q) + 1e-9);
    }
  }
});

test("a drawn line: it covers the whole width, also when it goes back, and a dot is no curve", () => {
  assert.equal(drawn([[0.5, 0.5]]), null);
  const c = drawn([[0.2, 0.3], [0.7, 0.8], [0.6, 0.1], [0.9, 0.4]])!;
  assert.equal(c.length, N + 1);
  assert.ok(c.every((v) => v >= 0 && v <= 1));
  assert.ok(Math.abs(c[0] - 0.3) < 1e-9 && Math.abs(c[N] - 0.4) < 1e-9);
  const f = fixed(c);
  assert.ok(Math.abs(at(c, f) - f) < 1e-9);
});

test("the proof speaks of the drawn step as far as it goes, and stops where the step is no contraction", () => {
  const say = (curve: number[]) => ownInProof({ curve, given: -1, a: 0.06, b: 0.93, steps: 1 });
  assert.equal(say(GIVEN[0]).length, 8);
  assert.match(say(GIVEN[2])[1], /stops here/);
  assert.equal(say(GIVEN[2]).length, 2);
  assert.match(say(Array(N + 1).fill(0.4))[1], /q = 0\.00/);
});

test("remainders name a number exactly when the divisors allow it, and a product is the greatest common divisor", () => {
  for (let i = 0; i < 2; i++) for (let j = 0; j < 3; j++) assert.equal(who({ n: 6, a: 2, b: 3 }, i, j).length, 1);
  assert.deepEqual(who({ n: 12, a: 2, b: 6 }, 0, 0), [0, 6]);
  assert.deepEqual(who({ n: 12, a: 2, b: 6 }, 0, 1), []);
  const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);
  for (let x = 1; x < 31; x++) for (let y = 1; y < 31; y++) for (let p = 1; p < 31; p++) assert.equal(isProduct(x, y, p), p === gcd(x, y));
});
