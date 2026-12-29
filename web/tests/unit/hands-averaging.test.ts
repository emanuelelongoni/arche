import assert from "node:assert/strict";
import { test } from "node:test";
import { average, blocks, free, list, lists, LONG, move, pair, PERMS, plane, RENAMINGS, sign, spot } from "../../components/study/hands/grp-averaging/sums.ts";

const near = (x: number, y: number) => assert.ok(Math.abs(x - y) < 1e-9, `${x} is not ${y}`);
const after = (s: readonly number[], t: readonly number[]) => t.map((i) => s[i]);
const at = (s: readonly number[]) => PERMS.findIndex((p) => String(p) === String(s));

test("a point of the plane is a list with the sum one, and the average of its six images is the centre", () => {
  const u = list([0.4, 0.9]);
  near(u.reduce((a, b) => a + b), 1);
  spot(u).forEach((x, k) => near(x, [0.4, 0.9][k]));
  const mean = [0, 1].map((k) => PERMS.reduce((s, p) => s + spot(move(p, u))[k], 0) / 6);
  near(mean[0], 0);
  near(mean[1], 0);
});

test("a list with the sum one that does not move exists only where the number of places is not zero", () => {
  const still = (n: number, p: number) => lists(n, p).filter((u) => u.every((x) => x === u[0])).length;
  assert.deepEqual([still(2, 2), still(3, 2), still(3, 3)], [0, 1, 0]);
  assert.deepEqual([lists(2, 2).length, lists(3, 2).length, lists(3, 3).length], [2, 4, 9]);
});

test("the names of the pairs are the orbits of the renamings on pairs", () => {
  const n = 4;
  const all = Array.from({ length: 256 }, (_, k) => [0, 1, 2, 3].map((i) => Math.floor(k / 4 ** i) % 4)).filter((s) => new Set(s).size === 4);
  const turn = (s: number[]) => s.every((x, i) => x === (s[0] + i) % n);
  const flip = (s: number[]) => s.every((x, i) => x === (s[0] - i + n) % n);
  const groups = { all, turns: all.filter(turn), "turns and flips": all.filter((s) => turn(s) || flip(s)), none: [[0, 1, 2, 3]] };
  for (const kind of RENAMINGS)
    for (let i = 0; i < n; i++)
      for (let j = 0; j < n; j++)
        for (let k = 0; k < n; k++)
          for (let l = 0; l < n; l++) assert.equal(groups[kind].some((s) => s[i] === k && s[j] === l), pair(kind, n, i, j) === pair(kind, n, k, l));
  assert.deepEqual(RENAMINGS.map((k) => free(k, 6)), [2, 4, 6, 36]);
});

test("the blocks respect products, and one entry of the large block can stand alone", () => {
  for (const s of PERMS)
    for (const t of PERMS) {
      const [a, b, c, d] = plane(s);
      const [e, f, g, h] = plane(t);
      assert.deepEqual(plane(after(s, t)).map((x) => x + 0), [a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h].map((x) => x + 0));
      assert.equal(sign(after(s, t)), sign(s) * sign(t));
    }
  assert.deepEqual(blocks([2, -1, -1, 0, 0, 0]), { one: 0, other: 0, big: [3, 0, 0, 3] });
  const back = PERMS.map((s) => PERMS[PERMS.findIndex((t) => at(after(s, t)) === 0)]);
  const alone = blocks(back.map((s) => plane(s)[0]));
  assert.deepEqual([alone.one, alone.other, ...alone.big].map((x) => x + 0), [0, 0, 3, 0, 0, 0]);
});

test("the averages of the second function come near to two thirds and to one third", () => {
  const f = LONG[1].f;
  assert.deepEqual([2, 8, 32, 4, 16, 64].map((n) => average(f, 0, n)), [1 / 2, 5 / 8, 21 / 32, 1 / 4, 5 / 16, 21 / 64]);
});
