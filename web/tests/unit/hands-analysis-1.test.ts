import assert from "node:assert/strict";
import test from "node:test";
import { LEAVES, compare, fate, go, halving, inside, walk, type Ball } from "../../components/study/hands/ana-near/halving.ts";
import { RULES, all } from "../../components/study/hands/ana-near/lamps.ts";
import { area, evening, gap, lastArea, lastGap, light, peak, type Ramp } from "../../components/study/hands/ana-near/ramps.ts";
import { between, dent, fraction, hull, ownPi, reached, size, tips, type Star, type Vec } from "../../components/study/hands/ana-near/shape.ts";

const upTo = (a: number, b: number) => Array.from({ length: b - a + 1 }, (_, i) => a + i);
const near = (x: number, y: number, e = 1e-9) => assert.ok(Math.abs(x - y) < e, `${x} ${y}`);

test("walks of x -> a + bx: what is said of them agrees with their first numbers", () => {
  for (const a of upTo(-9, 9)) for (const b of upTo(-6, 6)) for (const from of upTo(-9, 9)) {
    const s = { a, b, from };
    const w = walk(s, 12);
    const { usual, halving: h, goal } = fate(s);
    const steps = w.slice(1).map((x, i) => halving(x, w[i]));
    if (h === "still") assert.ok(w.every((x) => x === from));
    if (h === "arrives") assert.ok(halving(w[12], goal![0] / goal![1]) <= 2 ** -11 && go(s, goal![0] / goal![1]) === goal![0] / goal![1]);
    if (h === "gap") {
      assert.ok(steps[11] <= 2 ** -11 && upTo(-60, 60).every((x) => go(s, x) !== x));
      near(a + (b * goal![0]) / goal![1], goal![0] / goal![1]);
    }
    if (h === "never") assert.ok(steps.every((x) => x === steps[0] && x > 0));
    if (usual === "away") assert.ok(Math.abs(w[12] - w[11]) >= Math.abs(w[1] - w[0]) && Math.abs(w[12]) > Math.abs(w[8]));
    if (usual === "to-and-fro") assert.ok(w[2] === from && w[1] !== from);
  }
});

test("balls of the halving distance: two of them never overlap only in part", () => {
  assert.deepEqual([...LEAVES].sort((x, y) => x - y), upTo(0, 15));
  const balls: Ball[] = upTo(0, 15).flatMap((p) => upTo(0, 4).map((depth) => ({ p, depth })));
  const numbers = upTo(-32, 47);
  for (const a of balls) for (const b of balls) {
    const [A, B] = [a, b].map((o) => numbers.filter((x) => inside(o, x)));
    const both = A.filter((x) => B.includes(x)).length;
    const how = !both ? "apart" : both === A.length && both === B.length ? "same" : both === A.length ? "a in b" : both === B.length ? "b in a" : "in part";
    assert.equal(compare(a, b), how);
  }
  // Each ball is a run of neighbouring leaves of the tree.
  for (const o of balls) assert.equal(LEAVES.map((n) => (inside(o, n) ? "x" : ".")).join("").replace(/^\.+|\.+$/g, "").includes("."), false);
});

test("evenings: the area and the largest gap agree with a fine sum, and with their limits", () => {
  const ramps: Ramp[] = [-28, -10, -4, 0, 3, 14].flatMap((s) => [-10, -4, 0, 1, 14, 28].filter((t) => t >= s).map((t) => ({ s, t })));
  const xs = Array.from({ length: 60000 }, (_, i) => -30 + (i + 0.5) / 1000);
  for (const r of ramps) {
    for (const n of [1, 4]) {
      const gaps = xs.map((x) => Math.abs(light(r, x) - light(evening(n), x)));
      near(area(r, evening(n)), gaps.reduce((a, b) => a + b, 0) / 60000, 1e-4);
near(gap(r, evening(n)), gaps.reduce((a, b) => Math.max(a, b), 0), 2e-3);
    }
    near(area(r, evening(1e6)), lastArea(r), 1e-5);
    near(gap(r, evening(1e6)), lastGap(r), 1e-3);
    assert.ok(lastGap(r) >= 0.5);
    assert.equal(lastArea(r) < 1e-12, r.s === 0 && r.t === 0);
  }
});

test("evenings: the least upper bound of the gaps is exact, and it is said whether it is reached", () => {
  // A switch one minute after eight and evening 39: just before the jump the gap tends to 2/3, and there it is 1/3.
  const p = peak({ s: 1, t: 1 }, evening(39));
  near(p.v, 2 / 3, 1e-12);
  assert.ok(!p.reached && p.at === 1);
  // The quick hand and evening 99: the largest gap is 2/5, at 0.6 minutes.
  const q = peak({ s: 0, t: 1 }, evening(99));
  near(q.v, 2 / 5, 1e-12);
  near(q.at, 0.6, 1e-12);
  for (const a of upTo(-28, 28))
    for (const n of upTo(1, 99)) {
      const h = light(evening(n), a);
      near(gap({ s: a, t: a }, evening(n)), Math.max(h, 1 - h), 1e-12);
    }
});

test("lamps: the horizon gets a value exactly if the rule has a limit, and walks tend to what they wish for", () => {
  for (const { f, limit } of RULES) {
    const far = [...upTo(5000, 5100), 4096, 8192, 16384, 32768].map(f);
    if (limit === null) assert.ok(Math.max(...far) - Math.min(...far) > 0.9);
    else assert.ok(far.every((v) => Math.abs(v - limit) < 1e-3));
  }
  for (const k of upTo(1, 9))
    for (const w of all(k)) {
      const goal = w.goal(k);
      if (goal === null) assert.ok(Math.abs(1 / w.at(1000) - 1 / w.at(1001)) >= 0.5);
      else near(1 / w.at(1e6), goal, 1e-5);
    }
});

test("shapes: a dent is found exactly if the triangle inequality fails, and the hull has none", () => {
  const some = [0, 1, 2, 4];
  const V: Vec[] = upTo(-3, 3).flatMap((x) => upTo(-3, 3).map((y): Vec => [x, y]));
  for (const a of some) for (const b of some) for (const c of some) for (const d of some) {
    const s: Star = [a, b, c, d];
    const star = tips(s);
    if (star.length < 4) continue;
    const h = hull(star);
    const bad = (corners: Vec[]) => V.some((v) => V.some((w) => size(corners, [v[0] + w[0], v[1] + w[1]]) > size(corners, v) + size(corners, w) + 1e-9));
    assert.equal(!!dent(star), bad(star), s.join());
    assert.equal(bad(h), false);
    assert.ok(star.every((v) => size(star, v) > 1 - 1e-9 && size(star, v) < 1 + 1e-9 && size(h, v) < 1 + 1e-9));
    assert.ok(ownPi(h) > 3 - 1e-9 && ownPi(h) < 4 + 1e-9);
    const { c: least, C: most } = between(h);
    const ratio = Array.from({ length: 720 }, (_, i) => [Math.cos((i * Math.PI) / 360), Math.sin((i * Math.PI) / 360)] as Vec).map((v) => size(h, v) / (Math.abs(v[0]) + Math.abs(v[1])));
    near(Math.min(...ratio), least, 1e-9);
    near(Math.max(...ratio), most, 1e-9);
    for (const v of [least, most, ownPi(h), dent(star)?.sum ?? 1]) near(fraction(v)[0] / fraction(v)[1], v);
    // With n steps one comes into n times the hull, and to every point of it within a bounded distance.
    const places = reached(s, 6);
    assert.ok(places.every((v) => size(h, v) <= 6 + 1e-9));
  }
  assert.deepEqual([ownPi(hull(tips([1, 0, 1, 0]))), ownPi(hull(tips([2, 2, 2, 0])))], [4, 3]);
  // The numbers of the text: 331 corners within ten steps of the hexagon, 441 for the king, 221 for the streets.
  assert.deepEqual([[1, 1, 1, 0], [1, 1, 1, 1], [1, 0, 1, 0]].map((s) => reached(s as Star, 10).length), [331, 441, 221]);
});
