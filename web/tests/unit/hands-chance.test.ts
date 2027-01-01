import assert from "node:assert/strict";
import { test } from "node:test";
import { ends as extremes, hour, orbits, shares } from "../../components/study/hands/prob-chance/pairs.ts";
import { alike, law, mixed, opposed } from "../../components/study/hands/prob-chance/variable.ts";
import { between, play, right } from "../../components/study/hands/prob-chance/cards.ts";
import { stack, views } from "../../components/study/hands/prob-chance/buses.ts";
import { ahead, best, ends, mean } from "../../components/study/hands/prob-chance/stakes.ts";
import { answer, LIMIT, many, START, step, stops } from "../../components/study/hands/prob-chance/dart.ts";
import { blocks, dust, weight } from "../../components/study/hands/prob-chance/dust.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`);
const no = { red: false, green: false, both: false, swap: false };
const count = (t: object) => new Set(orbits({ ...no, ...t })).size;

test("no two buses on the beam overlap, and each stays at its number", () => {
  const X = (v: number) => 20 + 3.1 * v;
  for (let a = 0; a <= 90; a += 6)
    for (let b = 0; b <= 90; b += 2)
      for (let c = 0; c <= 90; c += 2) {
        const n = [a, b, c];
        const { all } = views(n);
        for (const wide of [n.map(() => 44 / Math.sqrt(3)), n.map((v) => 44 * Math.sqrt(all ? v / all : 0))]) {
          const low = stack(n.map(X), wide);
          for (let i = 0; i < 3; i++) {
            assert.ok(low[i] + wide[i] <= 80);
            for (let j = 0; j < i; j++) assert.ok(!wide[i] || !wide[j] || Math.abs(X(n[i]) - X(n[j])) >= (wide[i] + wide[j]) / 2 || low[i] >= low[j] + wide[j] || low[j] >= low[i] + wide[i]);
          }
        }
      }
});

test("the ends of a piece are exact up to the last toss, and a dart without an answer does not count", () => {
  for (const heads of [true, false]) {
    let d = step(START, true);
    while (d.tosses < LIMIT) d = step(d, heads);
    assert.equal((d.b - d.a) * 2 ** LIMIT, 1);
    assert.ok(Number.isInteger(d.a * 2 ** LIMIT));
  }
  const first = [true, ...Array(LIMIT - 1).fill(false)];
  let i = 0;
  const m = many(1 / 2, 3, () => (i < LIMIT ? first[i++] : false));
  assert.deepEqual(m, { yes: 3, tosses: 3 });
});

test("no end of a piece lies between a mark of the slider and the rounded number for it", () => {
  for (let k = 1; k < 200; k++) assert.equal(BigInt(Math.floor((k / 200) * 2 ** LIMIT)), (BigInt(k) << BigInt(LIMIT)) / 200n);
});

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

test("round the clock one trusted die fixes every hour, and no other single symmetry does", () => {
  assert.deepEqual([2, 6, 7, 12].map(hour), [2, 6, 1, 6]);
  const fixed = (t: object) =>
    [1, 2, 3, 4, 5, 6].every((h) => {
      const s = shares(orbits({ ...no, ...t }), h, true);
      const e = extremes(s);
      return s[e.low].in * s[e.high].all === s[e.high].in * s[e.low].all;
    });
  assert.ok(fixed({ red: true }) && fixed({ green: true }));
  assert.ok(!fixed({ both: true }) && !fixed({ swap: true }) && !fixed({ both: true, swap: true }));
});

test("one card of two: the chance of a right word, from all words of tosses", () => {
  for (const [a, b] of [[1, 2], [2, 4], [3, 5], [1, 9]]) {
    let sum = 0;
    // The first letter chooses the card, the others are tosses until heads.
    for (const first of [true, false])
      for (let t = 1; t <= 40; t++) {
        const word = [first, ...Array<boolean>(t - 1).fill(false), true];
        if (play(a, b, () => word.shift()!)) sum += 2 ** -(t + 1);
      }
    near(sum, right(a, b).n / right(a, b).d, 1e-9);
    near(right(a, b).n / right(a, b).d, 0.5 + between(a, b).n / between(a, b).d / 2);
  }
  near(right(3, 5).n / right(3, 5).d, 19 / 32);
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
  assert.deepEqual(best(ends([1, 2, 4, 0, 0, 0])), { loss: 7, reached: true });
  assert.deepEqual(best(ends([1, 1, 1])), { loss: 3, reached: false });
  assert.equal(best(ends([0, 0])).loss, 0);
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
  for (const p of [1 / 3, 0.5, 0.005, 1 / Math.PI]) {
    const s = stops(p, 30);
    s.forEach((d, i) => near(d.b - d.a, 2 ** -(i + 1)));
    near(s.filter((d) => d.yes).reduce((a, d) => a + d.b - d.a, 0), p, 1e-8);
    assert.ok(s.every((d) => (d.yes ? d.b <= p : d.a > p)));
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

test("the dust of longer and longer blocks keeps more than one half", () => {
  const long = (m: number) => blocks(m).reduce((s, [a, b]) => s + b - a, 0);
  for (const m of [0, 1, 2, 3, 4]) near(long(m), weight(m));
  assert.equal(blocks(4).length, 315);
  near(weight(1), 0.75);
  near(weight(60), 0.57757619, 1e-8);
});
