import "../../scripts/hooks.mjs";
import assert from "node:assert/strict";
import { test } from "node:test";

const { developments } = await import("../../lib/developments.ts");
const { plan } = await import("../../lib/inquiries.ts");
const { hasAtom, hasReading, loadAtom, titled } = await import("../../lib/repo.ts");
const { md } = await import("../../lib/render.ts");
const { key, open } = await import("../../lib/mcp/tell.ts");
const { onSite } = await import("../../lib/subjectKeys.ts");
const { subjects } = await import("../../lib/subjects.ts");

test("a name tells whether something is on the site", () => {
  for (const id of ["phys.force.energy", "x.phys.force.tunnel", "dev.phys.force.drag.four-against-one", "phys-force", "chem-shapes", "chem.shapes.vsepr", "logic-descriptions", "logic.descriptions.the", "x.logic.descriptions.the"]) assert.ok(!onSite(id), id);
  for (const id of ["logic.sentences.truth", "logic-sentences", "dev.ana.rates.swing.the-shadow-of-a-wheel", "x.ana.rates.taps", "geo-schemes", "abelian", "grp.actions.orbit"]) assert.ok(onSite(id), id);
});

test("no atom, reading, subject or tree of the plan is there that is not on the site, and nothing leads to one", () => {
  assert.ok(titled().every((t) => onSite(t.id)));
  assert.ok([...developments().keys()].every(onSite));
  assert.ok(!subjects().some((s) => s.key === "phys" || s.key === "chem"));
  assert.ok(!hasAtom("phys.force.energy") && loadAtom("phys.force.energy") === null && !hasReading("dev.phys.force.drag.four-against-one"));
  const readings = plan().trees.flatMap((t) => t.treatises.flatMap((s) => s.inquiries.flatMap((q) => q.readings)));
  const known = new Set(plan().trees.flatMap((t) => t.treatises.flatMap((s) => s.inquiries.map((q) => q.id))));
  assert.ok(!known.has("before-forces"));
  for (const r of readings) for (const to of [r.needs, r.helps, r.leads].flatMap(Object.keys)) assert.ok(known.has(to.split("/")[0]), `${r.id}: ${to}`);
});

test("an assistant is given neither the exercises nor the names of what is not on the site", () => {
  const page = "dev.phys.force.drag.four-against-one";
  for (const id of [`${page}/whole-proof`, `${page}#final`, `${page}/one-length`, "x.phys.force.tunnel"]) assert.equal(key(id), null, id);
  assert.ok(key("x.ana.rates.taps"));
  assert.equal(open(page), null);
  for (const id of ["ana.flux.work", "dev.ana.rates.swing.the-shadow-of-a-wheel"]) assert.doesNotMatch(open(id)!, /\bphys\./, id);
});

test("a link to a reading of another subject leaves its words, and does not promise it", () => {
  const html = md("See [the keys](/read/dev.phys.observers.one-constant.keys-on-a-string).");
  assert.match(html, /See the keys\./);
});
