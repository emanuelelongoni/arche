import assert from "node:assert/strict";
import { test } from "node:test";
import { exercise } from "../../lib/review/exercise.ts";

test("a review question of a path can be reviewed, and a question of a paper cannot", () => {
  const e = exercise("practice.sums-squares/review.two-neighbours");
  assert.match(e?.question ?? "", /2017/);
  assert.match(e?.answer ?? "", /2017/);
  assert.equal(exercise("practice.sums-squares/paper.four-numbers"), null);
  assert.equal(exercise("practice.../review.x"), null);
});
