import assert from "node:assert/strict";
import { test } from "node:test";
import "../../scripts/hooks.mjs";
import type { ClothIn, OrderIn } from "../../lib/views/types.ts";

const { covers, orderOf, pieces, reach, wayTo } = await import("../../lib/views/order.ts");
const { viewData } = await import("../../lib/views/data.ts");
const { sceneOf } = await import("../../lib/views/scenes/index.ts");
const { hall } = await import("../../lib/views/scenes/mobiles.ts");

// 4 rests on 3 and 2, both rest on 1, and 1 on 0; 5 stands alone.
const diamond = orderOf(6, [[4, 3], [4, 2], [3, 1], [2, 1], [1, 0]]);

test("a thing stands one step above the highest of what it needs", () => {
  assert.deepEqual(diamond.height, [0, 1, 2, 2, 3, 0]);
  assert.deepEqual(diamond.depth, [3, 2, 1, 1, 0, 0]);
  assert.deepEqual([...reach(diamond.up, 1)].sort(), [2, 3, 4]);
});

test("the way to a goal goes from the bottom up, and leaves out what is known with all beneath it", () => {
  assert.deepEqual(wayTo(diamond, [4], []), [0, 1, 2, 3, 4]);
  assert.deepEqual(wayTo(diamond, [4], [2]), [3, 4]);
  assert.deepEqual(wayTo(diamond, [4, 5], [1]), [5, 2, 3, 4]);
  assert.deepEqual(wayTo(diamond, [2], [4]), []);
});

test("a circle ends, and what follows from other ties is left out", () => {
  assert.deepEqual([...reach(orderOf(3, [[0, 1], [1, 2], [2, 0]]).down, 0)].sort(), [0, 1, 2]);
  assert.ok(orderOf(3, [[0, 1], [1, 2], [2, 0]]).height.every(Number.isFinite));
  assert.deepEqual(covers([new Set(), new Set([0]), new Set([0, 1])]), [[], [0], [1]]);
  assert.deepEqual(pieces(5, [[0, 1], [3, 1]]).map((p) => p.length), [3, 1, 1]);
});

const orders = Object.fromEntries((["rests-on", "throws-light-on", "is-a-case-of", "is-made-of"] as const).map((v) => [v, viewData(v) as OrderIn]));

test("prerequisites form no circle, and each storey is made of lower ones", () => {
  const { items, ties } = orders["rests-on"];
  const { height } = orderOf(items.length, ties);
  for (const [a, b] of ties) assert.ok(height[a] > height[b], `${items[a].id} and ${items[b].id}`);
  const made = orders["is-made-of"];
  for (const [a, b] of made.ties) assert.ok(made.items[a].floor! < made.items[b].floor!, `${made.items[a].id} and ${made.items[b].id}`);
});

test("everything in a view has a name, a subject and a place", () => {
  for (const [view, data] of Object.entries(orders)) {
    assert.ok(data.items.length > 100, view);
    assert.equal(new Set(data.items.map((x) => x.id)).size, data.items.length, view);
    const order = orderOf(data.items.length, data.ties);
    const scene = sceneOf(view as "rests-on", data, order, null, null);
    scene.items.forEach((i, k) => {
      const x = data.items[i];
      assert.ok(x.title && x.title !== x.id, x.id);
      assert.ok(x.subject === -1 || data.subjects[x.subject], x.id);
      assert.ok(scene.places[k]?.every(Number.isFinite), `${view}: ${x.id}`);
    });
    if (view !== "is-a-case-of") assert.equal(scene.items.length, data.items.length, view);
  }
});

test("every case can be brought into the hall of mobiles", () => {
  const data = orders["is-a-case-of"];
  const order = orderOf(data.items.length, data.ties);
  const last = pieces(data.items.length, data.ties).at(-1)![0];
  assert.ok(!hall(data, order, null, null).flat().includes(last));
  assert.equal(hall(data, order, null, last)[0].includes(last), true);
});

test("an idea of proof is listed with the theorems it proves, the widest first", () => {
  const { ideas, statements, subjects } = viewData("is-proved-by") as ClothIn;
  assert.ok(ideas.length > 50);
  ideas.forEach((x, i) => {
    assert.ok(i === 0 || ideas[i - 1].by.length >= x.by.length);
    for (const [s, all] of x.by) assert.ok(subjects[s] && all.length && all.every((k) => statements[k]), x.id);
  });
});
