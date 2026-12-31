import assert from "node:assert/strict";
import { test } from "node:test";
import { NEAR, pace, route, type Spot } from "../../components/study/hands/top-connected/people.ts";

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

test("three people in a field: short steps, nobody comes too near, and every free place is reached", () => {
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

test("three people in a field: round somebody who stands exactly in the way, and not through a gap that is too narrow", () => {
  const way = all([[296, 90], [330, 90], [480, 220]], [410, 90]);
  assert.deepEqual(way[way.length - 1], [410, 90]);
  assert.ok(way.length > 20);
  for (const [i, q] of all([[328.5, 150], [330, 116.03], [330, 183.97]], [331.5, 150]).entries()) assert.ok(i === 0 || Math.abs(q[0] - 330) > 0.1 || Math.abs(q[1] - 150) > NEAR);
});
