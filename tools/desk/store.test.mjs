import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { blamed, joined, onceEach, oneHead } from "./prepare.mjs";
import { Refused, Store, checks, decide, handing, sane, standing } from "./store.mjs";

const text = { id: "reading:dev.a.b", mark: "m1", title: "A", review: "read", lean: { claims: 2, open: 0, used: 1, bare: [] } };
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

test("a text that is being reworked can be commented on, not approved", (t) => {
  const s = desk(t), old = { ...text, rests: "It gets the new design first." };
  assert.throws(() => decide(s, old, "approve"), Refused);
  s.put("notes", "n1", note);
  decide(s, old, "back");
  assert.equal(standing(old, s.read()), "back");
});

test("a text that is not finished is approved only by an editor who was told", (t) => {
  const s = desk(t);
  assert.deepEqual(checks(text).lacks, []);
  assert.equal(checks(text).lean.state, "done");
  for (const half of [{ ...text, review: "talk" }, { ...text, lean: { claims: 2, open: 1, used: 0, bare: [] } }, { ...text, lean: { claims: 0, open: 0, used: 2, bare: [{ id: "a.b", title: "Zorn" }] } }]) {
    assert.equal(checks(half).lacks.length, 1);
    assert.throws(() => decide(s, half, "approve"), Refused);
    decide(s, half, "approve", { sure: true });
    assert.equal(standing(half, s.read()), "approved");
    s.drop("verdicts", text.id);
  }
  assert.equal(checks({ ...text, lean: { claims: 0, open: 0, used: 0, bare: [] } }).lean.state, "none");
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
  assert.equal(oneHead("---\nid: x\nraised: 1\nassumes:\n  - a\nraised: 1\n---\nraised: 2\n"), "---\nid: x\nraised: 1\nassumes:\n  - a\n---\nraised: 2\n");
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

test("a pull request answers for the files that do not build, not for those that lead to them or for the one below it", async (t) => {
  const repo = mkdtempSync(join(tmpdir(), "desk-"));
  t.after(() => rmSync(repo, { recursive: true }));
  const git = (...args) => execFileSync("git", ["-C", repo, "-c", "user.name=t", "-c", "user.email=t@localhost", "-c", "commit.gpgsign=false", ...args]);
  const branch = (name, from, file) => {
    git("checkout", "-q", "--detach", ...(from ? [`origin/${from}`] : []));
    mkdirSync(join(repo, "web"), { recursive: true });
    writeFileSync(join(repo, "web", file), name);
    git("add", ".");
    git("commit", "-qm", name);
    git("update-ref", `refs/remotes/origin/${name}`, "HEAD");
  };
  git("init", "-q");
  git("commit", "-q", "--allow-empty", "-m", "start");
  git("update-ref", "refs/remotes/origin/claude/inquiry-uniform-fibres", "HEAD");
  branch("below", null, "Live.tsx");
  branch("broken", "below", "parts.tsx");
  branch("fine", "below", "other.tsx");
  const pulls = [{ n: 1, branch: "below", base: "claude/inquiry-uniform-fibres" }, { n: 2, branch: "broken", base: "below" }, { n: 3, branch: "fine", base: "below" }];
  const names = async (error) => (await blamed(repo, pulls, error)).map((p) => p.n);
  assert.deepEqual(await names("    ./web/Live.tsx [Client Component SSR]\n    ./web/other.tsx [Server Component]\n\n./web/parts.tsx:3:1\nExport Vector doesn't exist\n"), [2]);
  assert.deepEqual(await names("./web/Live.tsx:3:1\nUnexpected token\n"), [1]);
  // The type checker runs inside `web` and leaves that out of the names.
  assert.deepEqual(await names("parts.tsx(65,7): error TS2304: Cannot find name 'bounds'.\nFailed to type check.\n"), [2]);
});
