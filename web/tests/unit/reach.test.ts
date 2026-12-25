import assert from "node:assert/strict";
import { test } from "node:test";
import { splitReach } from "../../lib/reach.ts";

test("what follows the heading is a part of its own, with where it stops", () => {
  const body = "*What each proof does*\n\nOne counts.\n\n*How far it reaches*\n\nIt climbs.\n\n*Where it stops*\n\nIn characteristic 2.\n";
  assert.deepEqual(splitReach(body), {
    differ: "*What each proof does*\n\nOne counts.",
    reach: "It climbs.\n\n*Where it stops*\n\nIn characteristic 2.",
  });
});

test("a comparison without the heading stays whole, and the words inside a sentence are no heading", () => {
  const body = "One asks *How far it reaches* and has no answer.";
  assert.deepEqual(splitReach(body), { differ: body, reach: "" });
});
