import assert from "node:assert/strict";
import { test } from "node:test";
import { choices, shuffled, type Known } from "../../lib/recognise.ts";

const all: Known[] = [
  { id: "a", near: ["b"] },
  { id: "b", near: [] },
  ...["c", "d", "e", "f"].map((id) => ({ id, near: [] })),
];
const uses = new Map([
  ["one", new Map([["a", 0]])],
  ["two", new Map([["a", 0], ["c", 0]])],
  ["three", new Map([["b", 0]])],
]);
const model = new Map([
  ["a", ["one", "two"]],
  ["b", ["three"]],
  ["c", ["two"]],
]);

test("each theorem comes once, with four different things to choose between", () => {
  const got = choices(all, model, uses);
  assert.equal(new Set(got.map((c) => c.about)).size, got.length);
  for (const c of got) assert.equal(new Set(c.options).size, 4);
});

test("one of the four is at work there, and the others are in none of its proofs", () => {
  for (const c of choices(all, model, uses)) {
    assert.ok(uses.get(c.about)!.has(c.technique));
    assert.deepEqual(c.options.filter((o) => uses.get(c.about)!.has(o)), [c.technique]);
  }
});

test("what is easily taken for it is among the four", () => {
  const one = choices(all, model, uses).find((c) => c.about === "one")!;
  assert.ok(one.options.includes("b"));
  // For "b" nothing is near, but "a" says that it is taken for "b": so it is left out, since a reader could defend it.
  assert.ok(!choices(all, model, uses).find((c) => c.about === "three")!.options.includes("a"));
});

test("the order looks like chance and is always the same", () => {
  assert.deepEqual(shuffled(["x", "y", "z"], "s"), shuffled(["z", "y", "x"], "s"));
  const orders = new Set(Array.from({ length: 20 }, (_, i) => shuffled(["x", "y", "z"], `${i}`).join("")));
  assert.ok(orders.size > 3);
});
