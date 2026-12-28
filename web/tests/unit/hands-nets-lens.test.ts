import assert from "node:assert/strict";
import test from "node:test";
import { INF, LONG, MAPS, SHORT, at, cross, rounds, through } from "../../components/study/hands/comb-nets/hours.ts";
import { along, cycles, fresh, gates, isException, isRing, reach, theta, twoColours, type Line } from "../../components/study/hands/comb-nets/nets.ts";
import { allowed, between, families, fiveAt, same, strands, units, winding } from "../../components/study/hands/top-lens/lens.ts";

const ring = (n: number): Line[] => Array.from({ length: n }, (_, i) => [i, (i + 1) % n]);

test("nets: how many orders can be reached", () => {
  const cases: [number, Line[], number, number][] = [
    [6, ring(6), 5, 24],
    [6, [...ring(6), [0, 2]], 120, 1],
    [6, [...ring(6), [0, 3]], 60, 2],
    [5, [[0, 1], [1, 2], [2, 0], [0, 3], [3, 4], [4, 0]], 4, 6],
    [7, [[0, 1], [1, 2], [2, 3], [3, 0], [0, 4], [4, 5], [5, 6], [6, 0]], 9, 80],
    [7, theta(1, 2, 2).lines, 120, 6],
    [7, theta(1, 1, 3).lines, 360, 2],
  ];
  for (const [n, lines, orders, classes] of cases) assert.deepEqual(reach(n, lines), { orders, classes }, JSON.stringify(lines));
});

test("nets: the theorem agrees with the search on every small net without a gate", () => {
  // All connected graphs on four and five places, and the nets with three ways on six and seven.
  const nets: [number, Line[]][] = [];
  for (const n of [4, 5]) {
    const all: Line[] = [];
    for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) all.push([a, b]);
    for (let m = 0; m < 1 << all.length; m++) nets.push([n, all.filter((_, i) => (m >> i) & 1)]);
  }
  const three: [number, number, number][] = [[0, 1, 3], [0, 2, 2], [1, 1, 2], [0, 2, 3], [0, 1, 4], [1, 1, 3], [1, 2, 2]];
  for (const w of three) nets.push([2 + w[0] + w[1] + w[2], theta(...w).lines]);
  let seen = 0;
  for (const [n, lines] of nets) {
    if (lines.length < n || gates(n, lines).length || new Set(lines.flat()).size < n) continue;
    const { orders } = reach(n, lines);
    let all = 1;
    for (let i = 2; i < n; i++) all *= i;
    if (orders === 0) continue;
    seen++;
    assert.equal(orders, isRing(n, lines) ? n - 1 : isException(n, lines) ? 120 : twoColours(n, lines) ? all / 2 : all, JSON.stringify(lines));
  }
  assert.ok(seen > 200, `${seen}`);
});

test("two rounds in the wrong order", () => {
  const four = (w: [number, number, number]) => {
    const net = theta(...w);
    const [l, r] = [net.round(1, 0), net.round(1, 2)];
    return { net, l, r, c: [l, r, [...l].reverse(), [...r].reverse()] };
  };
  const go = (n: number, walks: number[][]) => cycles(fresh(n, 0), walks.reduce(along, fresh(n, 0))).map((c) => c.length).sort();
  const one = four([4, 0, 4]);
  assert.deepEqual(go(10, one.c), [3]);
  const more = four([1, 3, 3]);
  assert.deepEqual(go(9, more.c), [2, 2]);
  const back = [...more.r].reverse();
  const shifted = [more.r, more.r, ...more.c, back, back, ...more.c];
  assert.deepEqual(go(9, shifted), [2, 2, 3]);
  assert.deepEqual(go(9, [...shifted, ...shifted]), [3]);
});

test("seven places: fractions modulo five", () => {
  const six = [0, 1, 2, 3, 4, INF];
  assert.equal(MAPS.length, 120);
  assert.equal(new Set(MAPS.map((m) => six.map((z) => at(m, z)).join())).size, 120);
  assert.deepEqual(six.map((z) => at(SHORT, z)), [1, 2, INF, 3, 4, 0]);
  assert.deepEqual(six.map((z) => at(LONG, z)), [1, 2, 3, 4, 0, INF]);
  // The two rounds of the hole make these two maps.
  const point = [-1, 2, INF, 0, 1, 4, 3];
  const net = theta(1, 2, 2);
  for (const [walk, map] of [[net.round(2, 1), LONG], [net.round(0, 1), SHORT]] as const) {
    const now = along(fresh(7, 0), walk);
    now.forEach((from, place) => place && assert.equal(point[place], at(map, point[from])));
  }
  for (const p of six) for (const q of six) for (const r of six) {
    if (p === q || q === r || p === r) continue;
    const m = through(p, q, r);
    const way = rounds(m);
    assert.ok(way.length <= 7);
    assert.equal(cross(p, q, r, at(m, 2)), 2);
  }
});

test("lens spaces: families and squares", () => {
  assert.deepEqual([5, 7, 8, 9, 10, 11, 12, 13].map((p) => families(p).length), [2, 2, 2, 2, 2, 3, 2, 4]);
  for (let p = 3; p <= 17; p++) {
    for (const q of units(p)) {
      const may = allowed(p, q);
      for (const r of same(p, q)) assert.ok(may.includes(r), `${p} ${q} ${r}`);
      if ([5, 8, 10, 12].includes(p)) assert.deepEqual(may, same(p, q));
      if ([7, 11].includes(p)) assert.deepEqual(may, units(p));
    }
  }
});

test("a line on the skin: it closes, and each piece stays in the square", () => {
  for (let p = 1; p <= 9; p++) for (let q = -14; q <= 14; q++) {
    const s = strands(p, q);
    for (const c of s.flat()) assert.ok(c > -1e-9 && c < 1 + 1e-9);
    s.forEach(([, , x, y], i) => {
      const [u, v] = s[(i + 1) % s.length];
      for (const d of [x - u, y - v]) assert.ok(Math.abs(d - Math.round(d)) < 1e-9);
    });
  }
});

test("from z to its sixth power: five zeros pass the circle at one half", () => {
  const turns = (s: number) => winding(Array.from({ length: 720 }, (_, i) => between(s, i / 720)));
  assert.deepEqual([0, 0.3, 0.49, 0.51, 0.7, 1].map(turns), [1, 1, 1, 6, 6, 6]);
  assert.equal(fiveAt(0.5), 1);
  for (const s of [0.2, 0.5, 0.9]) for (let j = 0; j < 5; j++) assert.ok(Math.hypot(...between(s, (2 * j + 1) / 10, fiveAt(s))) < 1e-9);
});
