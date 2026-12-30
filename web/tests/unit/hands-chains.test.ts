import assert from "node:assert/strict";
import { test } from "node:test";
import { after, board, chance, clashes, distance, last, paint, path, point, ring, shuffled, stays, times, upto, walk } from "../../components/study/hands/prob-chains/chains.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`);

test("two rooms: the difference of the starts is a power of minus one half", () => {
  const p = [[0.5, 0.5], [1, 0]];
  for (let t = 0; t < 9; t++) near(after(p, [1, 0], t)[0] - after(p, [0, 1], t)[0], (-0.5) ** t);
  near(stays(p)[0], 2 / 3, 1e-7);
});

test("the shares on the chessboard", () => {
  for (const [piece, all, corner] of [["knight", 336, 2], ["king", 420, 3]] as const) {
    const b = board(piece);
    assert.equal(b.flat().length, all);
    assert.equal(b[56].length, corner);
    const pi = stays(walk(b));
    b.forEach((to, s) => near(pi[s], to.length / all, 1e-6));
  }
  near(after(walk(board("knight")), point(64, 56), 401)[56], 0);
});

test("average times in small towns", () => {
  const row = walk([[1], [0, 2], [1]]), three = walk([[1, 2], [0, 2], [0, 1]]);
  near(times(row, 1)[0]!, 1); near(times(row, 0)[1]!, 3); near(times(three, 1)[0]!, 2);
  near(times(walk([[1], [0, 2], [1, 3], [2]]), 3)[0]!, 9);
  assert.equal(times(walk([[1], [0], [3], [2]]), 3)[0], null);
});

test("the exact distance after shuffling, compared with all orders of four cards", () => {
  let mu = new Map([["0123", 1]]);
  const d = shuffled(4, 7);
  for (let k = 1; k <= 7; k++) {
    const nu = new Map<string, number>();
    for (const [s, q] of mu) for (let i = 0; i < 4; i++) { const r = s.slice(1), t = r.slice(0, i) + s[0] + r.slice(i); nu.set(t, (nu.get(t) ?? 0) + q / 4); }
    mu = nu;
    near(([...mu.values()].reduce((s, q) => s + Math.abs(q - 1 / 24), 0) + (24 - mu.size) / 24) / 2, d[k]);
  }
  assert.equal(shuffled(52, 300).findIndex((x) => x <= 0.01), 281);
});

test("the last memory on an odd ring", () => {
  for (const n of [5, 11, 21]) for (const t of [3, 20, 60]) {
    const two = 2 * distance(ring(n, t), Array(n).fill(1 / n)), rho = Math.cos(Math.PI / n) ** t;
    assert.ok(rho <= two + 1e-12 && two <= Math.sqrt(n) * rho + 1e-12);
  }
  near(ring(5, 4)[0], 6 / 16); near(ring(5, 4)[1], 1 / 16);
});

test("dice, clocks and colourings by chance", () => {
  const r = chance(7);
  let same = 0, hours = Array<number>(12).fill(0), steps = 0;
  for (let k = 0; k < 2000; k++) { const row = Array.from({ length: 100 }, () => 1 + upto(r, 6)); if (new Set([0, 1, 2, 3, 4, 5].map((s) => path(row, s).at(-1))).size === 1) same++; }
  assert.ok(same > 1980);
  for (let k = 0; k < 6000; k++) { const [x, t] = last(12, r); hours[x]++; steps += t; }
  assert.equal(hours[0], 0); hours = hours.slice(1);
  hours.forEach((h) => near(h / 6000, 1 / 11, 0.02)); near(steps / 6000, 66, 2);
  const a = Array<number>(100).fill(0), b = a.map((_, i) => ((i % 10) + Math.floor(i / 10)) % 2);
  for (let k = 0; k < 8290; k++) { const c = upto(r, 100), q = upto(r, 9); paint(a, 10, c, q); paint(b, 10, c, q); assert.ok(clashes(b, 10) === 0); }
  assert.equal(clashes(a, 10), 0);
});
