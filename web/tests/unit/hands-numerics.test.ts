import assert from "node:assert/strict";
import test from "node:test";
import * as C from "../../components/study/hands/lin-numeric/calc.ts";
import * as S from "../../components/study/hands/ana-steps/steps.ts";
import { dot, send, singular, unit, type Vec } from "../../components/study/hands/lin-svd/plane.ts";

const near = (x: number, y: number, by = 1e-9) => assert.ok(Math.abs(x - y) <= by * Math.max(1, Math.abs(y)), `${x} ${y}`);

test("a pair of equations: the condition number bounds the gain, and the theorem bounds the error", () => {
  for (const s of [0, 0.3, 0.67, 0.9, 0.99]) {
    const [m, k] = [C.pair(s), C.condition(s)];
    const [s1, s2] = singular(m);
    near(s1 / s2, k);
    for (let t = 0; t < 180; t += 15) for (let u = 0; u < 180; u += 15) {
      const g = C.gain(m, unit(t), unit(u));
      assert.ok(g <= k * (1 + 1e-9) && g >= (1 / k) * (1 - 1e-9));
    }
    near(C.gain(m, unit(45), unit(135)), k);
    near(C.gain(m, unit(135), unit(45)), 1 / k);
    for (const y of [[1, 1], [0, 2], [2, 0.1], [1.01, 1], [0, 0], [-1, 1]] as Vec[]) {
      const j = C.judge(s, y);
      if (j.bound !== null) assert.ok(j.error <= j.bound + 1e-12);
    }
  }
  // There ε times κ is exactly 1, and the theorem says nothing.
  for (const s of [0.1, 0.4, 0.7]) assert.equal(C.judge(s, [s, s]).bound, null);
  near(C.gain(C.pair(0.99), [1.99, 1.99], [-0.01, 0.01]), 199);
});

test("elimination with three digits: the two orders of the reading, and what was solved", () => {
  const [bad, good] = [C.eliminate(0.0001, 3, false), C.eliminate(0.0001, 3, true)];
  assert.deepEqual([bad.x, bad.y, bad.back], [0, 1, [1, 0, 0]]);
  assert.deepEqual([good.x, good.y], [1, 1]);
  for (const t of [2, 3, 4, 5, 6]) for (let k = 1; k <= 6; k++) {
    const [p, e] = [10 ** -k, C.exact(10 ** -k)!];
    near(p * e[0] + e[1], 1);
    near(e[0] + e[1], 2);
    const g = C.eliminate(p, t, true);
    assert.ok(Math.abs(g.x! - e[0]) < 4 * 10 ** (1 - t) && Math.abs(g.y! - e[1]) < 4 * 10 ** (1 - t), `${t} ${k} ${g.x} ${g.y}`);
  }
  assert.equal(C.eliminate(1, 3, false).y, null);
});

test("an error sent home, two people who take turns, and the exchange", () => {
  const turn = { a: Math.cos(0.7), b: -Math.sin(0.7), c: Math.sin(0.7), d: Math.cos(0.7) };
  near(C.len(send(C.power(C.inverse(turn), 3), [0.3, 0.4])), 0.5);
  assert.deepEqual(send(C.power(C.inverse({ a: 1, b: 0, c: 2, d: 1 }), 2), [1, 0]).map((x) => x + 0), [1, -4]);
  const [clara, hugo] = [Math.atan2(-4, 1), Math.atan2(-1, 3)].map((t) => (t * 180) / Math.PI);
  near(C.factor(clara, hugo)!, 1 / 12);
  near(C.factor(clara, hugo, true)!, 12);
  for (const a of [20, 70, 100, 160]) for (const b of [10, 45, 130]) for (const x of [false, true]) {
    const way = C.stairs(a, b, [0.5, 1], 4, x);
    const f = C.factor(a, b, x)!;
    const at = x ? 0 : 1;
    for (let k = 2; k < way.length; k += 2) near(way[k][at], f * way[k - 2][at]);
    near(C.factor(a, b, false)! * C.factor(a, b, true)!, 1);
  }
  assert.equal(C.factor(0, 45), null);
  assert.equal(C.factor(45, 90), null);
});

test("walking downhill: a conjugate second walk ends at the lowest point, and spoils nothing", () => {
  for (const n of [1, 4, 25]) for (let t = 0; t < 180; t += 11) {
    const [p, q] = [unit(t), unit(C.conjugate(n, t))];
    near(C.inner(n, p, q), 0, 1e-9 * n);
    if (n === 1) near(dot(p, q), 0);
    const one = C.lowest(n, [2, 1], p);
    near(C.inner(n, one, p), 0, 1e-9 * n);
    near(C.len(C.lowest(n, one, q)), 0, 1e-8);
    for (const d of [-0.1, 0.1]) assert.ok(C.height(n, one) <= C.height(n, [one[0] + d * p[0], one[1] + d * p[1]]) + 1e-12);
  }
  // Near the lowest point without being conjugate, and a promise that is rounded up.
  assert.ok(Math.abs(C.inner(9, unit(159), unit(16))) > 0.008);
  assert.equal(C.atMost(69.642857, 1), "69.7");
  assert.equal(C.atMost(0.7, 1), "0.7");
  near(C.poly([1, 2, 5], 0), 1);
  near(C.poly([1, 2, 5], 5), 0);
});

test("solving with a shifted matrix turns towards the eigenvector nearest to the shift", () => {
  for (const mu of [-1, 0.5, 1.4, 2.6, 5]) {
    const m = C.inverse({ a: 2 - mu, b: 1, c: 1, d: 2 - mu });
    for (const t of [10, 30, 80, -50]) {
      const v = send(m, unit(45 + t));
      const w = unit(45 + C.turned(t, mu));
      near(Math.abs(v[0] * w[1] - v[1] * w[0]) / C.len(v), 0, 1e-9);
      let at = t;
      for (let k = 0; k < 90; k++) at = C.turned(at, mu);
      near(Math.abs(Math.cos((at * Math.PI) / 180)), mu > 2 ? 1 : 0, 1e-6);
    }
  }
});

test("steps: the tables of the readings", () => {
  const wrong = (m: number, n: number, d = 15) => Math.abs(Math.E - S.money(m, n, d));
  near(wrong(0, 10), 0.125, 1e-3);
  near(wrong(1, 10), 0.0042, 1e-4);
  near(wrong(2, 10), 0.000002, 1e-6);
  assert.equal(S.money(0, 100000, 6), 2.5);
  for (const [n, e] of [[100, 0.0134], [1000, 0.0013], [10000, 0.0021], [100000, 0.2183]]) near(wrong(0, n, 6), e, 5e-5);
  assert.equal(S.money(0, 16, 3), 2.67);
  near(wrong(1, 128, 5) / wrong(1, 256, 5), 37.5, 0.1);
  // Without rounding, doubling the steps gains something, and never more than the order says.
  for (const m of [0, 1, 2]) for (let k = 0; k < (m === 2 ? 7 : 12); k++) {
    const gain = wrong(m, 2 ** k) / wrong(m, 2 ** (k + 1));
    assert.ok(gain > 1 && gain < 2 ** [1, 2, 4][m] * 1.02, `${m} ${k} ${gain}`);
  }
  const rule = (a: number, n: number) => Math.abs(Math.E - S.moneyByRule(a, n));
  near(rule(-4, 5), 0.016, 1e-3);
  near(rule(-4, 10), 2.9, 0.1);
  near(rule(1, 10), 0.0095, 1e-4);
  assert.deepEqual(S.echo(-4, 6), [0, 1, -4, 21, -104, 521]);
  for (const [m, n, e] of [[0, 499, 7], [0, 501, 0.1], [1, 10, 0.00003], [2, 10, 0.67]]) {
    const got = Math.abs(S.thermometer(m, n)[n] - S.shown(1));
    assert.ok(got > e * 0.6 && got < e * 1.6, `${m} ${n} ${got}`);
  }
});

test("the rules exact for 1, t and t²: the family, its zeros, its echo and its error", () => {
  for (let a = -5; a <= 3; a += 0.25) {
    const step = (y: (t: number) => number, f: (t: number) => number) => y(2) - (a * y(1) + (1 - a) * y(0) + (2 - a / 2) * f(1) - (a / 2) * f(0));
    near(step(() => 1, () => 0), 0);
    near(step((t) => t, () => 1), 0);
    near(step((t) => t * t, (t) => 2 * t), 0);
    near(step((t) => t ** 3, (t) => 3 * t * t), S.oneStep(a));
    const w = S.otherZero(a);
    near(w * w, a * w + 1 - a);
    const e = S.echo(a, 400);
    assert.equal(e.every((x) => Math.abs(x) < 50), S.quiet(a), String(a));
  }
});

test("the swing: what each step does to the energy, and the whole numbers come back", () => {
  for (const h of [0.1, 0.7, 1, 1.9]) {
    const [q, p]: S.State = [0.3, -1.1];
    const E = q * q + p * p;
    const [e, i, s] = S.SWING.map((f) => f([q, p], h));
    near(e[0] ** 2 + e[1] ** 2, (1 + h * h) * E);
    near(i[0] ** 2 + i[1] ** 2, E / (1 + h * h));
    near(s[0] ** 2 + s[1] ** 2 - h * s[0] * s[1], E - h * q * p);
    for (const from of [[1000, 0], [7, -3], [0, 0], [12, 40]] as S.State[]) {
      assert.deepEqual(S.pull(S.push(from, h), h).map((x) => x + 0), from);
      const c = S.cycle(from, h);
      assert.ok(c.back);
      assert.equal(new Set(c.points.map(String)).size, c.points.length);
    }
  }
  assert.equal(S.cycle([1000, 0], 0.1).points.length, 1068);
  assert.deepEqual(S.push([-30, 22], 1.1), [30, 55]); // a tie, 60.5, goes to the even number 60
  assert.equal(S.orbit(2, 1, 6).length, 7);
});

test("the robot: the four moves bring it h sin h to the right", () => {
  for (const h of [0.1, 0.5, 1]) {
    const end = S.drive([0, 1, 2, 3], h).at(-1)!;
    near(end.x, h - h * Math.cos(h));
    near(end.y, -h * Math.sin(h));
    near(end.at, 0);
  }
});

test("the robot: what comes back exactly, and what only nearly", () => {
  const of = (list: string) => [...list].map((c) => "FLBR".indexOf(c));
  assert.deepEqual(S.exactly(of("FLRB")), { x: true, y: true, at: true });
  assert.ok(S.undone(of("FLRB")) && !S.undone(of("FLBR")) && !S.undone([]));
  assert.deepEqual(S.exactly(of("FLBBLFRR")), { x: false, y: false, at: true });
  assert.deepEqual(S.exactly(of("FLBRBLFR")), { x: true, y: true, at: true });
  assert.ok(!S.undone(of("FLBRBLFR")));
  // All lists of up to seven moves: the exact answer agrees with the numbers at a few sizes together.
  for (let n = 1; n <= 7; n++) for (let c = 0; c < 4 ** n; c++) {
    const list = Array.from({ length: n }, (_, i) => Math.floor(c / 4 ** i) % 4);
    const ends = [0.35, 0.8, 1.45].map((h) => S.drive(list, h).at(-1)!);
    const seen = { x: ends.every((e) => Math.abs(e.x) < 1e-9), y: ends.every((e) => Math.abs(e.y) < 1e-9), at: ends.every((e) => Math.abs(e.at) < 1e-9) };
    assert.deepEqual(S.exactly(list), seen, list.join(""));
  }
});
