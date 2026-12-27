import assert from "node:assert/strict";
import test from "node:test";
import { STEPS, mod7, places, town, type Field } from "../../components/study/hands/top-simplicial/net.ts";
import { running } from "../../components/study/hands/ana-forms/wires.ts";
import { curves, ends, flat, type Bars } from "../../components/study/hands/geo-manifolds/linkage.ts";
import { inside, turned, type Zero } from "../../components/study/hands/top-intersections/field.ts";
import { layers, strip } from "../../components/study/hands/top-degree/cloth.ts";
import { curve, distance, turns, type Point } from "../../components/study/hands/top-singular/turns.ts";
import { changed, met, onRoad, product, stepsOf, sum, total, type Table } from "../../components/study/hands/top-cohomology/table.ts";
import { closed, course, drift, heights, paid, tolls, ways } from "../../components/study/hands/top-cohomology/river.ts";

let seed = 7;
const rand = (n: number) => (seed = (seed * 48271) % 2147483647) % n;
const table = (): Table => ({ x: rand(7) - 3, y: rand(7) - 3, clocks: Array.from({ length: 7 }, () => rand(4)) });
/** A round trip on the roads: some steps, and then home. */
function trip(start: number) {
  const steps = Array.from({ length: rand(8) }, () => rand(6));
  const end = town(start, places(steps).at(-1)!);
  const missing = mod7(start - end);
  return missing ? [...steps, missing < 4 ? missing - 1 : 9 - missing] : steps;
}

test("a table has no disagreement around a field, and the clocks do not change a round trip", () => {
  for (let n = 0; n < 200; n++) {
    const t = table();
    for (let i = 0; i < 7; i++) {
      assert.ok(onRoad(t, i, 0) + onRoad(t, mod7(i + 1), 1) === onRoad(t, i, 2));
      assert.ok(onRoad(t, i, 1) + onRoad(t, mod7(i + 2), 0) === onRoad(t, i, 2));
      assert.ok(onRoad(t, i, 0) === -onRoad(t, mod7(i + 1), 3));
    }
    const start = rand(7);
    const steps = trip(start);
    const [a, b] = stepsOf(steps);
    assert.ok(mod7(a + 2 * b) === 0);
    assert.ok(sum(met(t, start, steps)) === t.x * a + t.y * b);
  }
  assert.equal(changed({ x: 1, y: 0, clocks: [0, 0, 0, 0, 0, 0, 0] }), 0);
  assert.equal(changed({ x: 1, y: 0, clocks: [0, 0, 1, 0, 0, 0, 0] }), 6);
});

test("the total of a product is seven times the area, whatever the clocks show", () => {
  for (let n = 0; n < 300; n++) {
    const [f, g] = [table(), table()];
    assert.ok(total(product(f, g)) === 7 * (f.x * g.y - f.y * g.x));
  }
});

test("a way from field to field crosses one road, and the way back crosses it with the other toll", () => {
  for (const kind of [0, 1] as const)
    for (const w of ways([2, -1, kind])) {
      const back = ways(w.to).filter((v) => v.to.join() === [2, -1, kind].join());
      assert.equal(back.length, 1);
      assert.deepEqual([back[0].road, back[0].step, back[0].toll], [w.road, w.step, -w.toll]);
    }
});

test("a closed river takes toll without disagreement, and a round trip pays the area over seven", () => {
  let seen = 0;
  let borders = 0;
  while (seen < 300) {
    const from: Field = [0, 0, rand(2) as 0 | 1];
    const start = rand(7);
    const steps: number[] = [];
    do steps.push(rand(3));
    while (!closed(start, from, steps) && steps.length < 60);
    if (!closed(start, from, steps)) continue;
    seen++;
    const t = tolls(start, from, steps);
    for (let i = 0; i < 7; i++) {
      assert.ok(t[i][0] + t[mod7(i + 1)][1] === t[i][2]);
      assert.ok(t[i][1] + t[mod7(i + 2)][0] === t[i][2]);
    }
    const [c, d] = drift(from, steps);
    assert.equal(course(from, steps).length, steps.length + 1);
    for (let k = 0; k < 5; k++) {
      const begin = rand(7);
      const s = trip(begin);
      const [a, b] = places(s).at(-1)!;
      assert.ok(sum(paid(t, begin, s)) * 7 === a * d - b * c);
    }
    const h = heights(t);
    assert.equal(h !== null, c === 0 && d === 0);
    if (h) borders++;
  }
  assert.ok(borders > 20);
  assert.equal(STEPS.length, 6);
});

test("what tongs around two wires add up is the sum of the turns times the currents", () => {
  const wires = [
    { at: [150, 200] as Point, current: 3 },
    { at: [320, 200] as Point, current: -2 },
  ];
  for (let n = 0; n < 200; n++) {
    const line = curve(Array.from({ length: 6 }, (): Point => [20 + rand(430), 20 + rand(360)]));
    if (wires.some((w) => distance(line, w.at) < 1)) continue;
    const end = running(line, wires).at(-1)!;
    assert.ok(Math.abs(end - wires.reduce((s, w) => s + w.current * turns(line, w.at), 0)) < 1e-9);
  }
});

test("the signs of the layers alternate, and their sum depends only on the ends", () => {
  for (let n = 0; n < 300; n++) {
    const line = strip(Array.from({ length: 6 }, (): [number, number] => [20 + rand(460), 30 + rand(270)]));
    const p = 20.5 + rand(460);
    const signs = layers(line, p).map((l) => l.sign);
    signs.slice(1).forEach((s, i) => assert.equal(s, -signs[i]));
    const [a, b] = [line[0][0], line.at(-1)![0]];
    const want = a < p && b > p ? 1 : a > p && b < p ? -1 : 0;
    assert.ok(sum(signs) === want);
  }
});

test("along a circle the arrow turns as often as the zeros inside say", () => {
  for (let n = 0; n < 200; n++) {
    const zeros: Zero[] = Array.from({ length: 4 }, () => ({ at: [rand(470), rand(400)], sign: rand(2) ? 1 : -1 }));
    const ring = { at: [100.5 + rand(270), 100 + rand(200)] as [number, number], r: 30.3 + rand(120) };
    const gap = Math.min(...zeros.map((z) => Math.abs(Math.hypot(z.at[0] - ring.at[0], z.at[1] - ring.at[1]) - ring.r)));
    if (gap < 7) continue;
    assert.ok(Math.abs(turned(zeros, ring).at(-1)! - inside(zeros, ring).reduce((s, z) => s + z.sign, 0)) < 1e-6);
  }
});

test("the positions of four bars form closed curves, as many as the rule of the engineers says", () => {
  for (let n = 0; n < 1500; n++) {
    const bars: Bars = [1 + rand(9), 1 + rand(9), 1 + rand(9), 1 + rand(9)];
    const all = curves(bars);
    for (const line of all)
      line.forEach((p, i) => {
        const [P, Q] = ends(bars, p);
        const [P2, Q2] = ends(bars, line[(i + 1) % line.length]);
        assert.ok(Math.abs(Math.hypot(P[0] - Q[0], P[1] - Q[1]) - bars[1]) < 1e-3);
        assert.ok(Math.hypot(P[0] - P2[0], P[1] - P2[1]) < 0.35 * bars[0] && Math.hypot(Q[0] - Q2[0], Q[1] - Q2[1]) < 0.35 * bars[2]);
      });
    if (flat(bars)) continue;
    const [s, x, y, l] = [...bars].sort((v, w) => v - w);
    assert.equal(all.length, l > s + x + y ? 0 : s + l < x + y ? 2 : 1);
  }
});
