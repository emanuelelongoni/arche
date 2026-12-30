import assert from "node:assert/strict";
import test from "node:test";
import { about, same as sameLine, unit, type V } from "../../components/study/hands/top-connected/axes.ts";
import { LAST, fold, folded, missing, pieces, type Cells } from "../../components/study/hands/top-connected/cells.ts";
import { NEAR, onCircle, onLine, step, turn } from "../../components/study/hands/top-connected/people.ts";
import { MID, P, Q, dust, height, spoils } from "../../components/study/hands/top-connected/routes.ts";
import { lcm, meets, shared } from "../../components/study/hands/top-connected/steps.ts";
import { places } from "../../components/study/hands/top-connected/waves.ts";
import { gcd } from "../../components/study/hands/numbers.ts";

const range = (n: number, from = 0) => Array.from({ length: n }, (_, i) => i + from);

test("a part of the line and its image: pieces and gaps, for every choice of the first cells", () => {
  for (let code = 0; code < 1 << 13; code++) {
    const s: Cells = range(LAST + 1).map((c) => c < 13 && !!(code & (1 << c)));
    const on = s.flatMap((x, c) => (x ? [c] : []));
    const convex = on.every((c, i) => i === 0 || c === on[i - 1] + 1);
    assert.equal(pieces(s).length <= 1, convex);
    assert.equal(missing(s) < 0, convex);
    if (!convex) assert.ok(!s[missing(s)] && on.some((c) => c < missing(s)) && on.some((c) => c > missing(s)));
    const image = folded(s);
    assert.deepEqual(new Set(image.flatMap((x, c) => (x ? [c] : []))), new Set(on.map(fold)));
    if (convex) assert.ok(pieces(image).length <= 1);
  }
});

test("each hole spoils one route and no other", () => {
  for (const h of dust(90)) {
    const m = spoils(h);
    if (m === null) assert.ok(h.x <= P.x || h.x >= Q.x);
    else {
      assert.ok(Math.abs(height(m, h.x) - h.y) < 1e-9);
      assert.ok(Math.abs(height(m + 1, h.x) - h.y) > 1e-9);
    }
  }
  assert.equal(height(70, MID), 70);
});

test("the curve has each height again and again, and the list leaves none out", () => {
  for (const a of [1, 0.1, 0.02])
    for (const y of range(41).map((i) => (i - 20) / 20)) {
      const list = places(y, a, 12);
      assert.equal(list.length, 12);
      list.forEach((x, i) => assert.ok(x > 0 && x <= a && Math.abs(Math.sin(1 / x) - y) < 1e-6 && (!i || x < list[i - 1])));
      // Between 1/a and the last angle the function sin t − y changes its sign only at the places of the list.
      if (Math.abs(y) < 1) {
        const end = 1 / list[11];
        let changes = 0;
        const f = (i: number) => Math.sin(1 / a + ((end + 0.01 - 1 / a) * i) / 7001) - y;
        for (let i = 1; i <= 7001; i++) if (f(i) * f(i - 1) < 0) changes++;
        assert.ok(Math.abs(changes - 12) <= (Math.abs(f(0)) < 1e-6 ? 1 : 0), `${a} ${y}: ${changes}`);
      }
    }
});

test("nobody overtakes on a line or on a circle", () => {
  let [line, ring] = [[120, 300, 500], [0.25, 0.55, 0.9]];
  let r = 7;
  const next = () => (r = (r * 16807) % 2147483647) / 2147483647;
  for (let k = 0; k < 4000; k++) {
    const i = Math.floor(next() * 3);
    line = step(line, i, next() * 640, 24, 616, NEAR);
    ring = turn(ring, i, next(), 0.06);
    assert.equal(onLine(line), "ABC");
    assert.equal(onCircle(ring), "ABC");
    assert.ok(line.every((x) => x >= 24 && x <= 616));
  }
  assert.equal(onLine([line[1], line[0], line[2]]), "BAC");
  assert.equal(onCircle([ring[1], ring[0], ring[2]]), "ACB");
});

test("the row of a common multiple meets both rows", () => {
  for (const a of range(9, 1)) for (const b of range(9, 1)) for (const c of range(9, 1)) for (const d of range(9, 1)) {
    if (gcd(a, b) > 1 || gcd(c, d) > 1) continue;
    const both = shared(a, b, c, d);
    assert.equal(both > 0, (a - c) % gcd(b, d) === 0);
    const m = lcm(b, d);
    for (const e of [1, 7, 11, 13]) {
      if (gcd(m, e) > 1) continue;
      const [i, j] = [meets(m, e, a, b), meets(m, e, c, d)];
      assert.ok(i >= 0 && (m + i * e - a) % b === 0 && m + i * e >= a);
      assert.ok(j >= 0 && (m + j * e - c) % d === 0 && m + j * e >= c);
    }
  }
  assert.equal(meets(4, 2, 1, 2), -1);
});

test("g n g⁻¹ turns about the axis that g has moved", () => {
  // Rodrigues: v turned through t about the unit vector u.
  const spin = (u: V, t: number, v: V): V => {
    const [c, s] = [Math.cos(t), Math.sin(t)];
    const dot = u[0] * v[0] + u[1] * v[1] + u[2] * v[2];
    const x: V = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]];
    return [0, 1, 2].map((i) => v[i] * c + x[i] * s + u[i] * dot * (1 - c)) as V;
  };
  for (const up of [0, 35, 90]) for (const g of [0, 65, 180, 360]) for (const n of [40, 180]) {
    const u = unit(up, -80);
    const w = about(u, g);
    const t = (n * Math.PI) / 180;
    let equal = true;
    for (const v of [[1, 0, 0], [0, 1, 0], [0.2, 0.3, 0.9]] as V[]) {
      const [p, q] = [about(spin(u, t, about(v, -g)), g), spin(w, t, v)];
      p.forEach((x, i) => assert.ok(Math.abs(x - q[i]) < 1e-9));
      if (spin(u, t, v).some((x, i) => Math.abs(x - p[i]) > 1e-9)) equal = false;
    }
    assert.equal(sameLine(u, w), up === 90 || g !== 65 && (g !== 180 || up === 0));
    assert.equal(equal, up === 90 || g === 0 || g === 360 || (up === 0 && g === 180 && n === 180));
  }
});
