import { test } from "node:test";
import assert from "node:assert/strict";
import { centre, cyclic, lists, made, motions, order, permutations, polygon, product, quaternions, run, type Table } from "../../components/study/hands/grp-nilpotent/groups.ts";
import { bracket, machine, runs, squares, tick, walk, type Matrix, type Step } from "../../components/study/hands/grp-nilpotent/nilpotent.ts";

const share = (g: Table) => g.mul.flatMap((r, x) => r.filter((v, y) => v === g.mul[y][x])).length / g.mul.length ** 2;
const s3 = polygon(3);
const s4 = permutations([[1, 0, 2, 3], [1, 2, 3, 0]]);

test("puts out eight lamps after eight ticks, and not three", () => {
  let row = [1, 0, 0, 0, 0, 0, 0, 0];
  for (let i = 0; i < 8; i++) row = tick(row);
  assert.deepEqual(row, [0, 0, 0, 0, 0, 0, 0, 0]);
  let odd = [1, 0, 0];
  for (let i = 0; i < 30; i++) odd = tick(odd);
  assert.ok(odd.includes(1));
});
test("nests commutators of matrices", () => {
  const e = (i: number, j: number): Matrix => [0, 1, 2, 3].map((r) => [0, 1, 2, 3].map((s) => +(r === s || (r === i && s === j))));
  assert.deepEqual(bracket(bracket(e(0, 1), e(1, 2)), e(2, 3)), e(0, 3));
  assert.deepEqual(bracket(bracket(e(0, 1), e(1, 2)), bracket(e(2, 3), e(1, 2))), e(0, 0));
});
test("knows the groups", () => {
  assert.deepEqual([s3, s4, quaternions(), product(cyclic(3), polygon(4)), lists(2, 2)].map((g) => [g.names.length, centre(g).length]), [[6, 1], [24, 1], [8, 2], [24, 6], [32, 2]]);
  assert.deepEqual(order(quaternions(), 2), 4);
  assert.deepEqual([polygon(3), polygon(4), lists(1, 3), lists(2, 2)].map(share), [1 / 2, 5 / 8, 11 / 27, 17 / 32]);
});
test("counts the pairs that generate", () => {
  const count = (g: Table) => g.names.flatMap((_, x) => g.names.filter((_, y) => made(g, [x, y]).size === g.names.length)).length / g.names.length ** 2;
  assert.deepEqual([polygon(4), polygon(8), quaternions(), s4, s3].map(count), [3 / 8, 3 / 8, 3 / 8, 3 / 8, 1 / 2]);
});
test("runs the machine", () => {
  const bad = s3.names.flatMap((_, x) => s3.names.filter((_, y) => run(s3, x, y).at(-1) !== s3.e));
  assert.equal(bad.length, 12);
});
test("finds the ways to move a normal subgroup", () => {
  const f = ["e", "(1 2)(3 4)", "(1 3)(2 4)", "(1 4)(2 3)"].map((v) => s4.names.indexOf(v));
  assert.deepEqual(motions(s4, f).map((m) => m.by.length), [4, 4, 4, 4, 4, 4]);
});
test("measures the area of a walk", () => {
  const steps = [..."xyxxyyXXXYYY"] as Step[];
  assert.deepEqual(walk(steps).c, 7);
  assert.deepEqual([...squares(steps).values()], [1, 1, 1, 1, 1, 1, 1]);
  assert.deepEqual(walk([..."yxYX"] as Step[]).c, -1);
});
test("brings every string back after at most eight runs", () => {
  const wires = (f: (i: number, j: number) => boolean) => Array.from({ length: 8 }, (_, i) => Array.from({ length: 8 }, (_, j) => +(j < i && f(i, j))));
  assert.deepEqual([wires((i, j) => i - j === 1), wires((i, j) => i - j === 3), wires((i, j) => i - j === 4)].map(runs), [8, 4, 2]);
  assert.deepEqual(machine(wires((_, j) => j === 0), [1, 0, 1, 0, 0, 0, 0, 0]), [1, 1, 0, 1, 1, 1, 1, 1]);
});
