import assert from "node:assert/strict";
import test from "node:test";
import { image, between, last, moved, neighbours, NET } from "../../components/study/hands/top-cohomology/moved.ts";
import { cut, rooms, type Net } from "../../components/study/hands/top-simplicial/cut.ts";
import { FIRST, HALF, HEXAGON, STEPS, basic, borderOfPart, corners, crossing, fieldTowns, inA, inside, onTyre, places, town } from "../../components/study/hands/top-simplicial/net.ts";
import { PROJECTIVE, TETRAHEDRON, left } from "../../components/study/hands/top-simplicial/turned.ts";
import { curve, turns, type Point } from "../../components/study/hands/top-singular/turns.ts";

type Chain = Map<string, number>;
const add = (c: Chain, x: number, y: number, k = 1) => {
  const [e, s] = x < y ? [`${x},${y}`, k] : [`${y},${x}`, -k];
  c.set(e, (c.get(e) ?? 0) + s);
};
const clean = (c: Chain) => [...c].filter(([, n]) => n).sort();
const walks = (length: number): number[][] => (length ? walks(length - 1).flatMap((w) => [0, 1, 2, 3, 4, 5].map((s) => [...w, s])) : [[]]);

test("the tyre: the fields on the map are the fourteen fields, and what a trip encloses has the trip as its border", () => {
  for (let start = 0; start < 7; start++)
    for (const kind of [0, 1] as const) assert.deepEqual(corners([2, -1, kind]).map((p) => town(start, p)).sort(), [...fieldTowns(onTyre(start, [2, -1, kind]))].sort());
  assert.equal(new Set([...Array(14).keys()].map((f) => [...fieldTowns(f)].sort().join())).size, 14);
  let bound = 0;
  for (let n = 0; n <= 5; n++)
    for (const steps of walks(n)) {
      const line = places(steps);
      const [a, b] = line.at(-1)!;
      if (town(0, [a, b]) !== 0) continue;
      const [m, k] = basic([a, b]);
      assert.ok(Number.isInteger(m) && Number.isInteger(k));
      assert.deepEqual([2 * m + k, 3 * k - m], [a, b]);
      if (a || b) continue;
      bound++;
      const trip: Chain = new Map();
      steps.forEach((_, i) => add(trip, town(3, line[i]), town(3, line[i + 1])));
      const border: Chain = new Map();
      for (const [f, turned] of inside(steps)) {
        const c = corners(f).map((p) => town(3, p));
        c.forEach((x, i) => add(border, x, c[(i + 1) % 3], turned));
      }
      assert.deepEqual(clean(border), clean(trip));
    }
  assert.ok(bound > 400);
});

test("two tubes: they share two rings, and the crossing depends on the sum of steps only", () => {
  const roads = (half: boolean) => new Set([...Array(14).keys()].filter((f) => HALF.has(f) === half).flatMap((f) => { const t = fieldTowns(f); return [[t[0], t[1]], [t[1], t[2]], [t[0], t[2]]].map((r) => r.sort().join("")); }));
  const [a, b] = [roads(true), roads(false)];
  assert.deepEqual([...a].filter((r) => b.has(r)).sort(), ["01", "02", "12", "35", "36", "45", "46"]);
  for (const steps of walks(5)) {
    const end = places(steps).at(-1)!;
    if (town(0, end) !== 0) continue;
    for (const start of [0, 1, 3, 6]) {
      const ends = borderOfPart(start, steps);
      assert.equal(ends.reduce((s, n, t) => (FIRST.has(t) ? s + n : s), 0), -crossing(ends) || 0);
      // The rings are the way (2, −1), so only the other basic class crosses.
      assert.equal(Math.abs(crossing(ends)), Math.abs(basic(end)[1]));
      assert.equal(inA(start, steps).length, steps.length);
    }
  }
});

test("six fields lie around town 0, and the trip around them is their border", () => {
  assert.equal(HEXAGON.size, 6);
  const steps = [1, 3, 5, 4, 0, 2]; // from 1: +2, −1, −3, −2, +1, +3
  assert.deepEqual(places(steps).map((p) => town(1, p)), [1, 3, 2, 6, 4, 5, 1]);
  assert.deepEqual(new Set(inside(steps).map(([f]) => onTyre(1, f))), HEXAGON);
  assert.equal(STEPS.length, 6);
});

const signs = (n: number): number[][] => (n ? signs(n - 1).flatMap((s) => [[...s, 1], [...s, -1]]) : [[]]);
test("signs: on the tetrahedron two choices cancel all, on the projective plane none, and half of the rest is never a border", () => {
  const all = signs(4).filter((s) => [...left(TETRAHEDRON, s).values()].every((n) => !n));
  assert.deepEqual(all, [[1, -1, 1, -1], [-1, 1, -1, 1]]);
  // A cycle of the projective plane is a border exactly if this map to Z/2 sends it to 0: it is 0 around each triangle, and 1 on w.
  const edges = [...left(PROJECTIVE, signs(10)[0]).keys()];
  assert.equal(edges.length, 15);
  const maps = Array.from({ length: 2 ** 15 }, (_, m) => new Map(edges.map((e, i) => [e, (m >> i) & 1])));
  const key = (x: string, y: string) => (x < y ? x + y : y + x);
  const w = ["02", "24", "14", "13", "03"];
  const tell = maps.find((f) => PROJECTIVE.triangles.every(([x, y, z]) => (f.get(key(x, y))! + f.get(key(y, z))! + f.get(key(x, z))!) % 2 === 0) && w.reduce((s, e) => s + f.get(e)!, 0) % 2)!;
  assert.ok(tell);
  for (const s of signs(10)) {
    const rest = [...left(PROJECTIVE, s)].filter(([, n]) => n);
    assert.ok(rest.every(([, n]) => Math.abs(n) === 2));
    assert.equal(rest.reduce((sum, [e]) => sum + tell.get(e)!, 0) % 2, 1);
  }
});

test("labels: with any labels that obey the rule, the rooms in the one sense are one more than in the other", () => {
  const whole: Net = { corners: [[0, 1], [0, 0], [1, 0]].map((at, i) => ({ at: at as [number, number], of: [i] })), triangles: [[0, 1, 2]] };
  const net = cut(cut(whole));
  assert.deepEqual([net.corners.length, net.triangles.length], [25, 36]);
  let seed = 7;
  const pick = (n: number) => (seed = (seed * 48271) % 2147483647) % n;
  for (let i = 0; i < 3000; i++) {
    const { same, other } = rooms(net, net.corners.map(({ of }) => of[pick(of.length)]));
    assert.equal(same - other, 1);
  }
});

test("pushed and cut: a step and its image, with the threads, are the border of the triangles between", () => {
  assert.deepEqual([NET.corners.length, NET.triangles.length], [25, 36]);
  const check = (walk: number[]) => {
    const want: Chain = new Map();
    const line = [...walk, ...moved(walk).reverse()];
    line.forEach((x, i) => { const y = line[(i + 1) % line.length]; if (x !== y) { assert.ok(neighbours(x).includes(y)); add(want, x, y); } });
    const got: Chain = new Map();
    between(walk).forEach((n, i) => NET.triangles[i].forEach((x, k, t) => add(got, x, t[(k + 1) % 3], n)));
    assert.deepEqual(clean(got), clean(want));
  };
  for (let x = 0; x < NET.corners.length; x++) {
    assert.ok(last(x) === x || neighbours(x).includes(last(x)));
    for (const y of neighbours(x)) {
      assert.ok([1, 3].includes(image(x, y).length));
      check([x, y]);
      for (const z of neighbours(y)) check([x, y, z]);
    }
  }
});

test("turns: a ring counts one, its reverse minus one, twice around two, and outside nothing", () => {
  const ring: Point[] = Array.from({ length: 8 }, (_, i) => [200 + 100 * Math.cos((i * Math.PI) / 4), 200 - 100 * Math.sin((i * Math.PI) / 4)]);
  assert.equal(turns(curve(ring), [200, 200]), 1);
  assert.equal(turns(curve([...ring].reverse()), [200, 200]), -1);
  assert.equal(turns(curve([...ring, ...ring]), [210, 190]), 2);
  assert.equal(turns(curve(ring), [400, 200]), 0);
});
