import assert from "node:assert/strict";
import { test } from "node:test";
import { clear, NEAR, pace, route, type Spot } from "../../components/study/hands/top-connected/people.ts";

const far = (a: Spot, b: Spot) => Math.hypot(a[0] - b[0], a[1] - b[1]);
/** Walk the whole way in short steps, and give back every place on it. */
const all = (at: Spot[], to: Spot) => {
  const seen: Spot[] = [at[0]];
  for (let left = route(at, 0, to); left.length; ) {
    const next = pace([seen[seen.length - 1], at[1], at[2]], 0, left, 6);
    seen.push(next.spot);
    left = next.left;
  }
  return seen;
};
/** The least distance from a point to a segment, by trying many places on it. */
const nearest = (p: Spot, q: Spot, o: Spot) => Math.min(...Array.from({ length: 41 }, (_, i) => far([p[0] + (i / 40) * (q[0] - p[0]), p[1] + (i / 40) * (q[1] - p[1])], o)));

test("three people in a field: short steps, distance kept and the wanted place reached in the sampled arrangements", () => {
  let seed = 7;
  const next = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
  const spot = (): Spot => [24 + 592 * next(), 24 + 252 * next()];
  for (let n = 0; n < 300; n++) {
    const [a, b, c, to] = [spot(), spot(), spot(), spot()];
    if ([far(a, b), far(a, c), far(b, c), far(to, b), far(to, c)].some((d) => d < NEAR)) continue;
    const way = all([a, b, c], to);
    assert.ok(far(way[way.length - 1], to) < 1e-6);
    way.slice(1).forEach((q, i) => {
      assert.ok(far(way[i], q) <= 6 + 1e-9);
      for (const o of [b, c]) assert.ok(nearest(way[i], q, o) >= NEAR - 1e-5);
    });
  }
});

/** Every step keeps the distance from both who wait, also between its ends. */
const keeps = (way: Spot[], others: Spot[]) => way.slice(1).forEach((q, i) => others.forEach((o) => assert.ok(nearest(way[i], q, o) >= NEAR - 1e-5)));
const arrives = (at: Spot[], to: Spot) => {
  const way = all(at, to);
  assert.ok(far(way[way.length - 1], to) < 1e-6);
  keeps(way, at.slice(1));
  return way;
};

test("three people in a field: round somebody who stands exactly in the way, and round a gap that is too narrow", () => {
  assert.ok(arrives([[296, 90], [330, 90], [480, 220]], [410, 90]).length > 20);
  const [b, c]: Spot[] = [[330, 116.03], [330, 183.97]];
  assert.equal(clear([328.5, 150], [331.5, 150], [b, c]), false);
  arrives([[328.5, 150], b, c], [331.5, 150]);
  // Along the lower edge there is room for one person beside Ben.
  arrives([[24, 276], [50, 241], [480, 220]], [160, 210]);
});

test("three people in a field: in a corner one may be shut in, and nobody walks away from the wanted place", () => {
  const shut = all([[24, 24], [50, 50], [480, 220]], [160, 210]);
  assert.ok(shut.every(([x, y]) => x < 50 && y < 50));
  keeps(shut, [[50, 50], [480, 220]]);
  const [here, b, c, to]: Spot[] = [[347, 120], [330, 90], [364, 90], [347, 90]];
  const way = all([here, b, c], to);
  assert.ok(far(way[way.length - 1], to) <= far(here, to));
  keeps(way, [b, c]);
});

test("three people in a field: a blocked next step ends the walk", () => {
  const way = route([[160, 210], [330, 90], [480, 220]], 0, [320, 210]);
  assert.deepEqual(pace([[160, 210], [196, 210], [480, 220]], 0, way, 6), { spot: [160, 210], left: [] });
});
