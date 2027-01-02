import assert from "node:assert/strict";
import { test } from "node:test";
import { bounded, hull } from "../../scenes/reversed.js";

test("the body and its partner on the page Upside down, also where three corners fall together or the middle is almost on a side", () => {
  assert.deepEqual(hull([[0, 0], [0, 0], [0, 0]]), [[0, 0]]);
  assert.equal(hull([[0, 0], [1, 1], [2, 2]]).length, 2);
  const a = 1 / 51200;
  assert.equal(bounded(hull([[-1 - a, -1], [1, 1 - a], [0, 1]]))?.length, 3);
  assert.equal(bounded(hull([[0, 0], [1, 0], [0, 1]])), null);
});
