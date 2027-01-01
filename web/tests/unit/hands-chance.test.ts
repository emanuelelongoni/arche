import assert from "node:assert/strict";
import { test } from "node:test";
import { ends as extremes, orbits, shares } from "../../components/study/hands/prob-chance/pairs.ts";
import { alike, law, mixed, opposed } from "../../components/study/hands/prob-chance/variable.ts";
import { views } from "../../components/study/hands/prob-chance/buses.ts";
import { ahead, ends, mean } from "../../components/study/hands/prob-chance/stakes.ts";
import { answer, many, START, step } from "../../components/study/hands/prob-chance/dart.ts";
import { dust } from "../../components/study/hands/prob-chance/dust.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`);
const no = { red: false, green: false, both: false, swap: false };
const count = (t: object) => new Set(orbits({ ...no, ...t })).size;

test("the orbits on 36 pairs of dice", () => {
  assert.equal(count({}), 36);
  assert.equal(count({ red: true }), 6);
  assert.equal(count({ red: true, green: true }), 1);
  assert.equal(count({ swap: true }), 21);
  assert.equal(count({ red: true, swap: true }), 1);
  // Turning both dice together keeps equal, opposite and neighbouring sides apart.
  assert.deepEqual(shares(orbits({ ...no, both: true }), 7).map((s) => s.all).sort((a, b) => a - b), [6, 6, 24]);
  const s = shares(orbits({ ...no, both: true }), 7);
  const e = extremes(s);
  assert.equal(s[e.low].in, 0);
  assert.equal(s[e.high].in, s[e.high].all);
});

test("variables with the same law", () => {
  const x = [0, 0, 1, 1, 1, 5];
  assert.deepEqual(law(x), [{ value: 0, many: 2 }, { value: 1, many: 3 }, { value: 5, many: 1 }]);
  assert.equal(alike(x), 60);
  for (const y of [opposed(x), ...[0, 1, 2, 3, 4, 5, 6].map((t) => mixed(x, t))]) assert.deepEqual(law(y), law(x));
  assert.deepEqual(opposed([1, 2, 3, 4, 5, 6]), [6, 5, 4, 3, 2, 1]);
});

test("the average seen from inside is the mean plus variance over mean", () => {
  const v = views([10, 50, 60, 0]);
  near(v.inside!, v.mean + v.variance / v.mean);
  assert.equal(views([0, 0]).inside, null);
});

test("stakes on a fair coin leave the average at zero", () => {
  for (const s of [[1, 2, 4, 8], [3, 0, 7], [0, 0]]) {
    near(ends(s).reduce((a, o) => a + o.weight, 0), 1);
    near(mean(ends(s)), 0);
  }
  near(ahead(ends([1, 2, 4, 8])), 15 / 16);
});

test("one coin gives every chance, and needs two tosses on average", () => {
  for (const p of [1 / 3, 0.5, 0.7]) {
    // Go through all words of 20 letters that are still open.
    let open = [START], yes = 0, tosses = 0;
    for (let n = 1; n <= 20; n++) {
      open = open.flatMap((d) => [step(d, true), step(d, false)]);
      yes += open.filter((d) => answer(d, p) === true).length / 2 ** n;
      tosses += (n * open.filter((d) => answer(d, p) !== null).length) / 2 ** n;
      open = open.filter((d) => answer(d, p) === null);
      assert.ok(open.length <= 1);
    }
    near(yes, p, 1e-5);
    near(tosses, 2, 1e-4);
  }
  const heads = many(0.3, 10, () => true);
  assert.deepEqual(heads, { yes: 0, tosses: 10 });
});

test("the dust has the length (j/4)^m", () => {
  for (const ok of [[true, true, false, true], [true, false, false, true], [false, true, false, false], [true, true, true, true], [false, false, false, false]]) {
    const j = ok.filter(Boolean).length;
    for (const m of [0, 1, 2, 3, 4]) near(dust(ok, m).reduce((s, [a, b]) => s + b - a, 0), (j / 4) ** m);
  }
  assert.deepEqual(dust([true, true, true, true], 3), [[0, 1]]);
});
