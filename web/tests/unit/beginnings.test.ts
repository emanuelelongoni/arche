// What stands first on a page that somebody opens for the first time.
import "../../scripts/hooks.mjs";
import assert from "node:assert/strict";
import { test } from "node:test";

const { exerciseSets, FIRST, IN_A_SET } = await import("../../lib/techniques.ts");
const { claimPages } = await import("../../lib/falsePages.ts");
const { claimHtml } = await import("../../lib/false.ts");
const { inline } = await import("../../lib/render.ts");
const { shelves } = await import("../../lib/themes.ts");

test("the practice begins with the theorems that were chosen for it, and has each theorem once", () => {
  const all = exerciseSets().flat().map((e) => e.about);
  assert.deepEqual(all.slice(0, FIRST.length), FIRST);
  assert.equal(FIRST.length % IN_A_SET, 0);
  assert.equal(new Set(all).size, all.length);
});

test("the false claims of analysis begin with the real line, and no family is lost", () => {
  const families = claimPages().get("ana")!.families.map((f) => f.name);
  assert.equal(families[0], "ana-line");
  assert.ok(families.indexOf("ana-cstar") > families.indexOf("ana-continuity"));
});

test("Reference opens with every subject of the plan that has entries, by the names of the plan", () => {
  const all = shelves();
  assert.deepEqual(all.slice(0, 2).map((s) => s.title), ["Groups", "Linear algebra"]);
  for (const s of all) assert.ok(s.families.length && s.themes.length, s.id);
});

test("several paragraphs on one line leave no tag without its partner", () => {
  assert.equal(inline("One.\n\nTwo."), "One.<br>Two.");
  const h = claimHtml("ring.spec.false-improper");
  assert.equal(h.split("<p>").length, h.split("</p>").length);
});
