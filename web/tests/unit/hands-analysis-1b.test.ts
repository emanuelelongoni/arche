import assert from "node:assert/strict";
import test from "node:test";
import { best, meeting, pairs, value, walking } from "../../components/study/hands/ana-cont/knots.ts";
import { arrive, average, find, jumps, kilometre, long, pieces, spot, told, total, type Race } from "../../components/study/hands/ana-cont/race.ts";
import { PLACES, lowest, marks } from "../../components/study/hands/ana-cont/ruler.ts";
import { offer } from "../../components/study/hands/ana-cont/shop.ts";
import { arrival, corners, place, posts, whole } from "../../components/study/hands/ana-cont/stories.ts";
import { FIELDS } from "../../components/study/hands/ana-cont/tolerance.ts";
import { creep, lengths, type Open } from "../../components/study/hands/ana-line/creep.ts";
import { ROWS, end, nest, selected, type Half } from "../../components/study/hands/ana-line/halving-row.ts";
import { closer, cut, family, grow, off } from "../../components/study/hands/ana-line/paper.ts";

const upTo = (a: number, b: number) => Array.from({ length: b - a + 1 }, (_, i) => a + i);
const near = (x: number, y: number, e = 1e-9) => assert.ok(Math.abs(x - y) < e, `${x} ${y}`);
/** Every list of `n` of the given things. */
const lists = <T>(from: T[], n: number): T[][] => (n ? lists(from, n - 1).flatMap((l) => from.map((x) => [...l, x])) : [[]]);

test("runs: the window finds a kilometre of the average time exactly if there is one", () => {
  const races: Race[] = [5, 6].flatMap((n) => lists([100, 130, 180], n).map((pace) => ({ pace })));
  for (const at of upTo(1, 5)) for (const secs of [10, 60, 120]) races.push(...lists([120, 150], 6).map((pace) => ({ pace, rest: { at, secs } })));
  for (const r of races) {
    const mean = average(r);
    near(total(r), r.pace.reduce((a, b) => a + b, 0) + (r.rest?.secs ?? 0));
    const x = find(r, mean);
    if (x !== null) near(kilometre(r, x), mean, 1e-6);
    // By the definition: the values at many places, and between them where the window does not jump.
    const last = long(r) - 1;
    const seen = upTo(0, 1000 * last).map((i) => kilometre(r, i / 1000));
    if (x === null) assert.ok(seen.every((v) => Math.abs(v - mean) > 1e-6), JSON.stringify(r));
    if (x === null && !r.rest) assert.ok(r.pace.length === 5 && (seen.every((v) => v < mean) || seen.every((v) => v > mean)));
    for (const p of pieces(r)) near(kilometre(r, (p.x0 + p.x1) / 2), (p.v0 + p.v1) / 2);
  }
  // The jumps: the value is the one from the left, and the graph shows both.
  const lamp = (pace: number[], at: number): Race => ({ pace, rest: { at, secs: 60 } });
  for (const pace of lists([120, 150], 6)) for (const at of upTo(1, 5)) for (const j of jumps(lamp(pace, at))) {
    near(j.v, kilometre(lamp(pace, at), j.x));
    near(j.after, kilometre(lamp(pace, at), j.x + 1e-7), 1e-3);
    near(Math.abs(j.after - j.v), 60);
  }
  assert.deepEqual(jumps(lamp([150, 150, 150, 150, 150, 150], 2)).map((j) => [j.x, j.v, j.after].map(Math.round)), [[0, 300, 360], [1, 360, 300]]);
  // Both jumps cross the average, and still it is taken; and a jump that only touches it leaves it out.
  assert.equal(spot(find(lamp([120, 120, 150, 150, 150, 210], 3), 320)!), "about 1.67");
  assert.equal(find(lamp([120, 120, 140, 166, 170, 184], 3), 320), null);
  // A hit just behind a jump is told on its own side of it.
  const close: Race = { pace: [150, 150, 240, 240, 90, 92], rest: { at: 2, secs: 30 } };
  near(find(close, average(close))!, 1 / 270);
  assert.deepEqual([spot(1 / 270), spot(0.5 - 1 / 700), spot(1 / 2)], ["about 0.004", "about 0.499", "0.50"]);
  assert.deepEqual([told(320), told(800 / 3), spot(0.5)], ["5:20", "about 4:26.7", "0.50"]);
  // The run of the text: every kilometre takes 4:48, and none the average of 5:00.
  const day = { pace: [174, 114, 174, 114, 174] };
  assert.ok(average(day) === 300 && upTo(0, 15).every((i) => Math.abs(kilometre(day, i / 10) - 288) < 1e-9) && find(day, 300) === null);
  // A rest at the lamp post makes the time of arrival jump behind it, and not at it.
  const r = { pace: [120, 120, 120], rest: { at: 1, secs: 60 } };
  assert.deepEqual([arrive(r, 0.5), Math.round(arrive(r, 0.5001) - 60)], [120, 120]);
});

test("two stories: the place undoes the arrival, and the arrival undoes the place where she does not rest", () => {
  for (const on of lists([0, 60], 9)) {
    const o = { pace: 270, rests: on };
    for (const x of upTo(0, 40)) near(place(o, arrival(o, x / 20)), x / 20);
    for (const t of upTo(0, Math.floor(whole(o) / 7)).map((i) => i * 7)) {
      const back = arrival(o, place(o, t));
      assert.ok(back <= t + 1e-6);
      const resting = posts.some((p, i) => on[i] && t > arrival(o, p) + 1e-6 && t <= arrival(o, p) + on[i] + 1e-6);
      assert.equal(t - back > 1e-6, resting);
    }
    for (const [t, x] of corners(o)) near(place(o, t), x);
  }
});

test("five points: the pair becomes level, and the largest value is found or missing", () => {
  for (const k of lists([0, 0.3, 0.55, 1], 5)) {
    const { up, down, level } = pairs(k);
    if (up && down) {
      const [p, q] = up[0] < down[0] ? [up, down] : [down, up];
      const [x, y] = walking(p, q, meeting(k, p, q));
      assert.ok(x < y);
      near(value(k, x), value(k, y), 1e-9);
    }
    const seen = upTo(0, 400).map((i) => value(k, i / 400));
    const ascending = seen.every((v, i) => !i || v > seen[i - 1]);
    const descending = seen.every((v, i) => !i || v < seen[i - 1]);
    assert.equal(!level && !(up && down), ascending || descending);
    for (const [left, right, moved] of lists([true, false], 3)) {
      const { sup, at, runs } = best(k, left, right, moved);
      const f = (x: number) => (x === 0.5 && moved ? 0 : value(k, x));
      const inside = upTo(0, 400).map((i) => i / 400).filter((x) => (left || x > 0) && (right || x < 1));
      near(sup, Math.max(...k));
      if (at !== null) assert.ok(inside.includes(at) && f(at) === sup);
      else assert.ok(inside.every((x) => f(x) < sup) && runs.length > 0);
    }
  }
});

test("the ruler: the marks in a window, the highest first", () => {
  const all = upTo(1, 60).flatMap((q) => upTo(-60, 5 * q).map((p) => lowest(p, q)).filter((m) => m.q === q));
  for (const c of [...PLACES.map((p) => p.x), 0, 2 / 5, 1, 7 / 3]) for (const k of upTo(0, 4)) {
    const d = 2 ** -k;
    const by = all.filter((m) => Math.abs(m.p / m.q - c) < d - 1e-12).map((m) => m.q);
    const got = marks(c, d, 5);
    assert.deepEqual(got.slice(0, 5).map((m) => m.q), by.slice(0, 5));
    assert.ok(got.every((m) => Math.abs(m.p / m.q - c) < d));
  }
  assert.ok(marks(Math.SQRT2, 2 ** -18, 1)[0].q > 300);
  // The ends of a window around a fraction do not belong to it, also where the computer rounds: 4/3 - 1 = 1/3.
  assert.ok(!marks(4 / 3, 1, 160, { p: 4, q: 3 }).some((m) => m.q === 3 && (m.p === 1 || m.p === 7)));
  for (const b of upTo(1, 30)) for (const a of upTo(0, 30)) for (const k of [0, 1, 2]) {
    const own = lowest(a, b);
    for (const m of marks(a / b, 2 ** -k, 40, own)) assert.ok(BigInt(Math.abs(m.p * own.q - own.p * m.q)) * BigInt(2 ** k) < BigInt(own.q * m.q));
  }
  assert.deepEqual(marks(1 / 2, 1 / 4, 1, { p: 1, q: 2 }), [{ p: 1, q: 3 }, { p: 2, q: 3 }]);
});

test("the wild shop comes as close as it was asked to every amount and price", () => {
  for (const d of [100, 1000, 10000]) for (const x of upTo(-20, 20)) for (const y of upTo(-20, 20)) {
    const o = offer(x / 10, y / 10, d);
    near(o.amount, x / 10, 1 / d);
    near(o.price, y / 10, 1 / d);
    near(o.amount, o.r / o.d + (o.s / o.d) * Math.SQRT2);
  }
});

test("one tolerance for all: the page refutes a number, or it is good", () => {
  for (const { name, f, uniform, beat } of FIELDS) for (const eps of [1, 0.5, 0.1]) {
    let given = false;
    for (const k of upTo(0, 20)) {
      const delta = 2 ** -k;
      const hit = beat(eps, delta);
      if (hit) {
        assert.ok(Math.abs(hit.x - hit.y) < delta, name);
        near(Math.abs(f(hit.x) - f(hit.y)), eps, 1e-4);
        assert.equal(given, false);
      } else {
        given = true;
        const xs = upTo(0, 1000).map((i) => i / 1000);
        for (const x of xs) assert.ok(f(Math.min(1, x + delta * 0.999999)) - f(x) < eps);
      }
    }
    assert.equal(given, uniform, name);
  }
});

test("paper: the number changes its sign, cutting ends, and the better fraction stays on its side", () => {
  for (const p of upTo(1, 80)) for (const q of upTo(1, 80)) {
    const s = { p, q };
    assert.equal(off(grow(s)), -off(s));
    if (p >= q) {
      assert.deepEqual(cut(grow(s)), s);
      const c = cut(s);
      // By hand: a square of side q, then one of side p - q, and what is left is not longer the other way.
      const [left, side] = [q - (p - q), p - q];
      assert.equal(!!c, side > 0 && left >= side);
      if (c) assert.ok(off(c) === -off(s) && c.p < p && c.q < q);
      const { all, own } = family(s, 3);
      assert.ok(all[own].p === p && !cut(all[0]) && all.length === own + 4);
      // The long side is always the first number, so the sign says whether a sheet is too long.
      for (const a of all) assert.ok(a.p >= a.q && a.q > 0 && off(a) > 0 === (Math.max(a.p, a.q) / Math.min(a.p, a.q)) ** 2 > 2);
    }
    const b = closer(s);
    assert.ok(off(b) * off(s) > 0 && Math.sign(b.p / b.q - p / q) === -Math.sign(off(s)));
    assert.ok(Math.abs((b.p / b.q) ** 2 - 2) < Math.abs((p / q) ** 2 - 2) / 2);
  }
  assert.deepEqual(closer({ p: 0, q: 1 }), { p: 1, q: 1 });
  assert.equal(off({ p: 297, q: 210 }), 9);
});

test("halves: the terms are the fractions of the rule, and the ends are exact", () => {
  for (const n of upTo(1, 500)) {
    near(ROWS[0].x(n), n % 2 ? 1 / 3 + 1 / (3 * n) : 2 / 3 - 1 / (3 * n));
    assert.deepEqual(ROWS[1].exact(n), [1, n]);
    for (const r of ROWS) for (const d of upTo(2, 30)) assert.ok(r.exact(n)[0] % d || r.exact(n)[1] % d);
  }
  assert.deepEqual(upTo(1, 6).map((n) => ROWS[3].exact(n)), [[1, 2], [1, 3], [2, 3], [1, 4], [3, 4], [1, 5]]);
  assert.deepEqual([0, 1, 0.0625, 0.6875].map(end), [[0, 1], [1, 1], [1, 16], [11, 16]]);
});

test("halves: what is said to be finite is counted, and the selected terms lie where they should", () => {
  for (const row of ROWS) for (const n of upTo(1, 7)) for (const halves of lists<Half>([0, 1], n)) {
    const [u, v] = nest(halves).at(-1)!;
    const seen = upTo(1, 12000).filter((i) => u <= row.x(i) && row.x(i) <= v);
    const count = row.count(u, v);
    if (count < Infinity) assert.equal(seen.length, count, `${row.name} ${u} ${v}`);
    else {
      assert.ok(seen.at(-1)! > 10000, `${row.name} ${u} ${v}`);
      const got = selected(row, halves);
      assert.equal(got.length, n);
      nest(halves).slice(1).forEach(([a, b], k) => assert.ok(a <= row.x(got[k]) && row.x(got[k]) <= b && (!k || got[k] > got[k - 1])));
    }
  }
});

test("umbrellas: the creeping stops at the first point that is not covered", () => {
  const some: Open[] = [[-2, 3], [-1, 5], [0, 6], [3, 8], [4, 9], [5, 11], [8, 12], [1, 2]];
  for (const n of upTo(0, 4)) for (const all of lists(some, n)) {
    const { used, stop } = creep(all, 10);
    // The ends are whole, so whole numbers and halves are enough.
    const dry = (x: number) => all.some(([u, v]) => u < x && x < v);
    const first = upTo(0, 20).map((i) => i / 2).find((x) => !dry(x)) ?? null;
    assert.equal(stop, first);
    if (stop === null) {
      assert.ok(lengths(all) > 10 && upTo(0, 20).every((i) => used.some((k) => all[k][0] < i / 2 && i / 2 < all[k][1])));
    }
  }
});
