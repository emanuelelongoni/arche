import assert from "node:assert/strict";
import { test } from "node:test";
import { CUBE, TETRA, act, crossed, dot, fold, length, mirrors, order, rooms, twice } from "../../components/study/hands/grp-mirrors/mirrors.ts";
import { back, images, lines } from "../../components/study/hands/grp-mirrors/candles.ts";
import { SHELF, SOLID, reach } from "../../components/study/hands/grp-mirrors/moves.ts";
import { sum, tiles, total } from "../../components/study/hands/grp-mirrors/orders.ts";
import { arrows, returns, run } from "../../components/study/hands/grp-mirrors/game.ts";

import { pull, strands, wrong } from "../../components/study/hands/grp-mirrors/strands.ts";

const near = (a: number[], b: number[]) => a.every((x, i) => Math.abs(x - b[i]) < 1e-6);

test("six candles at 60 degrees, ten at 72, and five in the middle", () => {
  const n = (a: number, t: number) => images(a, t, 999).flat().length;
  assert.deepEqual([n(60, 20), n(72, 20), n(72, 36), n(45, 10), n(50, 7)], [6, 10, 5, 8, 36]);
  for (let a = 5; a <= 175; a++) assert.equal(n(a, 1.25), 2 * back(a));
  assert.equal(lines(72).length, 5);
});

test("rooms, mirrors, and the length as the number of mirrors between", () => {
  for (const [g, r, m, h] of [[TETRA, 24, 6, 4], [CUBE, 48, 9, 6]] as const) {
    assert.equal(rooms(g).length, r);
    assert.equal(mirrors(g).length, m);
    for (const x of rooms(g)) assert.equal(length(g, x.word), x.word.length);
    assert.equal(rooms(g).at(-1)!.word.length, m);
    for (const w of ["123", "132", "213", "231", "312", "321"]) assert.equal(order(g, w), h);
    assert.equal(crossed(g, "12321").length, 5);
  }
  assert.ok(near(act(CUBE, rooms(CUBE).at(-1)!.word, CUBE.walls[0]), CUBE.walls[0].map((x) => -x)));
  const w = act(TETRA, rooms(TETRA).at(-1)!.word, TETRA.walls[0]);
  assert.ok(near(w, TETRA.walls[2].map((x) => -x)));
  assert.ok(Math.abs(dot(CUBE.walls[1], CUBE.walls[2]) + Math.SQRT1_2) < 1e-9);
});

test("folding keeps the room and ends with a shortest word", () => {
  for (const g of [TETRA, CUBE])
    for (const start of ["1212", "123213213", "3213231", "11", "121321121321"]) {
      let w = start;
      for (let p = twice(g, w); p; p = twice(g, w)) {
        const next = fold(w, p);
        assert.ok(near(act(g, next, g.middle), act(g, w, g.middle)));
        w = next;
      }
      assert.equal(w.length, length(g, w));
    }
});

test("sixteen shortest words, all joined by moves", () => {
  const all = reach(SHELF, "121321", false);
  assert.equal(all.size, 16);
  assert.equal(all.get("323123"), 6);
  const least = (t: typeof SHELF, w: string) => Math.min(...[...reach(t, w).keys()].map((x) => x.length));
  assert.equal(least(SHELF, "13212312"), length(TETRA, "13212312"));
  assert.equal(least(SHELF, "2312132"), length(TETRA, "2312132"));
  assert.equal(least(SOLID, "232321323"), length(CUBE, "232321323"));
});

test("triangles on the sphere, in the plane and in the disc", () => {
  for (const [p, q, r] of [[2, 3, 3], [2, 3, 4], [2, 3, 5], [2, 2, 5], [2, 2, 2], [3, 2, 4]]) assert.equal(tiles(p, q, r, 400).length, total(p, q, r));
  assert.deepEqual([sum(3, 3, 3), sum(2, 4, 4), sum(2, 3, 6)], [0, 0, 0]);
  assert.ok(sum(2, 3, 7) < 0);
  for (const t of tiles(2, 3, 7, 300)) assert.ok(t.edge.every(([x, y]) => Math.hypot(x, y) < 1));
  const n = (o: number[], k: number) => tiles(o[0], o[1], o[2], 600).filter((t) => t.word.length === k).length;
  assert.deepEqual([0, 1, 2, 3].map((k) => n([3, 3, 3], k)), [1, 3, 6, 9]);
});

test("the game returns after 4, 6, 8, 12 steps or never", () => {
  assert.deepEqual([returns(0, 0), returns(1, 1), returns(1, 2), returns(2, 1), returns(1, 3), returns(3, 1)], [4, 6, 8, 8, 12, 12]);
  for (const [p, q] of [[2, 2], [1, 4], [4, 1], [5, 1], [3, 2], [0, 1], [2, 0]]) assert.equal(returns(p, q), Infinity);
  assert.deepEqual(run(1, 3, 6), [[1, 0], [1, 1], [2, 1], [2, 1], [1, 1], [1, 0], [-1, 0]]);
  assert.equal(arrows(2, 2), null);
});

test("strands that cross twice are pulled apart until only wrong pairs cross", () => {
  for (const start of [[1, 2, 3, 1, 2, 3], [2, 1, 3, 2, 3, 1, 4, 3], [1, 1], [4, 3, 4, 3, 4, 1]]) {
    const end = (w: number[]) => strands(w, 5).rows.at(-1)!;
    let w = start;
    for (let p = pull(strands(w, 5).pairs); p; p = pull(strands(w, 5).pairs)) w = w.filter((_, i) => !p!.includes(i));
    assert.deepEqual(end(w), end(start));
    assert.equal(w.length, wrong(end(start)));
  }
  assert.equal(wrong(strands([1, 2, 3, 4, 1, 2, 3, 1, 2, 1], 5).rows.at(-1)!), 10);
});
