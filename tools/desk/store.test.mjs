import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { joined, onceEach } from "./prepare.mjs";
import { Refused, Store, decide, handing, sane, standing } from "./store.mjs";

const text = { id: "reading:dev.a.b", mark: "m1", title: "A" };
const at = "2026-12-26T20:00:00Z";
const note = { text: text.id, words: "Say why.", title: "A", at, spot: { kind: "Figure", quote: "The stick", heading: "Dust" } };
function desk(t) {
  const folder = mkdtempSync(join(tmpdir(), "desk-"));
  t.after(() => rmSync(folder, { recursive: true }));
  return new Store(folder);
}

test("a text with an open comment cannot be approved, only sent back", (t) => {
  const s = desk(t);
  assert.throws(() => decide(s, text, "back"), Refused);
  s.put("notes", "n1", note);
  assert.throws(() => decide(s, text, "approve"), Refused);
  decide(s, text, "back");
  assert.equal(standing(text, s.read()), "back");
});

test("a text comes back when each comment is settled, and can then be approved", (t) => {
  const s = desk(t);
  s.put("notes", "n1", note);
  decide(s, text, "back");
  s.put("replies", "n1", { words: "Which stick?", at });
  assert.equal(standing(text, s.read()), "back");
  s.put("replies", "n1", { words: "Done.", settles: true, at });
  assert.equal(standing(text, s.read()), "open");
  decide(s, text, "approve");
  assert.equal(standing(text, s.read()), "approved");
});

test("an approval holds only for the text that was read", (t) => {
  const s = desk(t);
  decide(s, text, "approve");
  assert.equal(standing({ ...text, mark: "m2" }, s.read()), "open");
  s.put("notes", "n1", note);
  assert.equal(standing(text, s.read()), "open");
});

test("what is still being written can be commented on, not approved", (t) => {
  const s = desk(t);
  assert.throws(() => decide(s, { ...text, draft: true }, "approve"), Refused);
});

test("names cannot lead out of the folder", () => {
  for (const id of ["../x", "a/b", "", ".hidden", "a\0", 3]) assert.equal(sane("notes", id), false);
  assert.equal(sane("else", "a"), false);
  assert.equal(sane("verdicts", text.id), true);
});

test("a reading without the new design can be commented on, not approved", (t) => {
  const s = desk(t), old = { ...text, unraised: true };
  assert.throws(() => decide(s, old, "approve"), Refused);
  s.put("notes", "n1", note);
  decide(s, old, "back");
  assert.equal(standing(old, s.read()), "back");
});

test("what Claude gets holds everything once", (t) => {
  const s = desk(t);
  s.put("notes", "n1", note);
  decide(s, text, "back");
  const first = handing(s.read(), [text]);
  for (const part of ["Sent back", text.id, "Say why.", "The stick", 'under "Dust"']) assert.ok(first.words.includes(part), part);
  s.put("notes", "n1", { ...note, handed: at });
  s.put("verdicts", text.id, { ...s.all("verdicts")[text.id], handed: at });
  assert.equal(handing(s.read(), [text]).words, "");
});

test("a link that two branches add stands once", () => {
  assert.equal(onceEach("a:\n  x: 1\n  x: 2\nb:\n  x: 3\n"), "a:\n  x: 1\nb:\n  x: 3\n");
});

test("what two branches add to the list of things that compute is kept from both", () => {
  const with_ = (name) => `"use client";\nimport { ${name}, type ${name}State } from "./${name}";\nimport "./x.css";\nexport const OBJECTS = {\n  old: {\n    show: 1,\n  },\n  ${name.toLowerCase()}: {\n    show: (s) => <${name} s={s} />,\n  },\n};\nconst x = {\n};\n`;
  const both = joined(with_("Swing"), with_("Boat"));
  assert.equal(both.match(/^  \w+: \{$/gm).join(), "  old: {,  swing: {,  boat: {");
  assert.equal(both.match(/^import .* from/gm).length, 2);
  assert.ok(both.startsWith('"use client";'));
  assert.equal(joined(both, with_("Boat")), both);
});
