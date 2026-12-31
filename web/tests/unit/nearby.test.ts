// Which examples, false claims and problems stand on the page of an entry.
import assert from "node:assert/strict";
import { test } from "node:test";
import "../../scripts/hooks.mjs";

const { furthest, incoming } = await import("../../lib/repo.ts");

const needs = new Map(Object.entries({ order: ["group"], torsion: ["order"], normal: ["group"], group: [] as string[] }).map(([k, v]) => [k, new Set(v)]));

test("an entry is shown with the furthest of what it requires", () => {
  assert.deepEqual(furthest(new Set(["group", "order", "torsion", "normal"]), needs), ["torsion", "normal"]);
  assert.deepEqual(furthest(new Set(["group"]), needs), ["group"]);
  assert.deepEqual(furthest(new Set(["unknown", "group"]), needs), ["unknown", "group"]);
  assert.deepEqual(furthest(new Set(), needs), []);
  assert.deepEqual(furthest(new Set(["a", "b"]), new Map([["a", new Set(["b"])], ["b", new Set(["a"])]])), ["a", "b"]);
});

test("a requirement that others rest on fills no list, but is still a use", () => {
  // It requires abelian groups, monoids and the order of a group, and none of these rests on another of them.
  const example = "grp.foundations.eg-residues-under-addition";
  assert.ok(incoming("grp.foundations.abelian-group").examples.includes(example));
  const group = incoming("grp.foundations.group");
  assert.ok(!group.examples.includes(example) && group.usedBy.length > group.examples.length);
});

test("a page keeps some examples even if each of them has a further requirement", () => {
  const { examples } = incoming("grp.permutations.symmetric-group");
  assert.ok(examples.length > 0 && examples.length <= 8);
});
