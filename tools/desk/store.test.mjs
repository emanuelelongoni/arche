import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { test } from "node:test";
import { read } from "./again.mjs";
import { barred, blamed, checkout, fromGit, joined, mergeOptions, onceEach, oneByOne, oneHead, together } from "./prepare.mjs";
import { dated, numbers, register } from "./gaps.mjs";
import { once, shared, whole } from "./imports.mjs";
import { both, closed, lines } from "./rules.mjs";
import { Refused, Store, again, checks, decide, handing, letGo, offered, passes, release, sane, standing, waits } from "./store.mjs";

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

const finished = (id, more) => ({ ...text, id, title: id, ready: true, route: "lot", why: "Batch “b”.", batch: "b", asked: false, ...more });

test("the editor's approval stands in for the reading for the house style, and for nothing else", (t) => {
  const s = desk(t), unread = { ...text, ready: false, house: false, route: "yours", why: "It stands on the front page.", asked: true };
  assert.equal(passes(unread, s.read(), [unread]), null);
  decide(s, unread, "approve", { sure: true, how: "read" });
  assert.equal(passes(unread, s.read(), [unread]), "read");
  for (const lack of [{ review: "talk" }, { draft: true }, { rests: "It is reworked." }, { lean: { claims: 1, open: 1, used: 0, bare: [] } }]) assert.equal(passes({ ...unread, ...lack }, s.read(), [unread]), null);
});

test("a text that the editor sent back comes back to them, although its route would not ask", (t) => {
  const s = desk(t), page = finished("page:a", { batch: null });
  assert.equal(again(page, s.read()).asked, false);
  s.put("notes", "n1", { ...note, text: page.id });
  s.put("replies", "n1", { words: "Changed.", settles: true, at });
  assert.equal(again({ ...page, mark: "m2" }, s.read()).asked, true);
});

test("an inquiry whose own claims are not listed is not finished, although every theorem it names is certified", () => {
  const found = checks({ ...text, review: "read", lean: { used: 20, bare: [], unlisted: true } });
  assert.equal(found.lean.state, "open");
  assert.match(found.lacks.join(" "), /not listed/);
});

test("a batch passes when its drawn texts are approved, and stops at a comment on any of them", (t) => {
  const s = desk(t), drawn = finished("reading:a", { asked: true }), mate = finished("reading:b"), late = finished("reading:c", { ready: false }), all = [drawn, mate, late];
  const how = () => all.map((x) => passes(x, s.read(), all));
  assert.deepEqual(how(), [null, null, null]);
  decide(s, drawn, "approve", { how: "read" });
  assert.deepEqual(how(), ["read", "batch", null]);
  s.put("notes", "n1", { ...note, text: late.id });
  assert.deepEqual(how(), ["read", null, null]);
});

test("a batch of which nothing was drawn, or the drawn text changed, does not pass", (t) => {
  const s = desk(t), drawn = finished("reading:a", { asked: true }), mate = finished("reading:b");
  assert.equal(passes(mate, s.read(), [mate]), null);
  decide(s, drawn, "approve");
  assert.equal(passes(mate, s.read(), [{ ...drawn, mark: "m2" }, mate]), null);
});

test("what the editor should read never goes by itself, what is automatic does", (t) => {
  const s = desk(t), mine = finished("story:A", { route: "yours", batch: null, asked: true }), small = finished("reading:b", { route: "automatic", batch: null });
  assert.equal(passes(mine, s.read(), [mine]), null);
  assert.equal(passes(small, s.read(), [small]), "automatic");
  assert.equal(passes({ ...small, ready: false }, s.read(), [small]), null);
  s.put("verdicts", mine.id, { verdict: "approve", mark: mine.mark, title: "A", at }); // from before the desk kept how
  assert.equal(passes(mine, s.read(), [mine]), "listed");
});

test("one yes covers the list that was seen, and no other", (t) => {
  const s = desk(t), small = finished("reading:b", { route: "automatic", batch: null, why: "A small correction." }), drill = { id: "drills:z", mark: "d1", title: "Z", route: "automatic", why: "Exercises.", ready: true };
  const seen = release(s.read(), [small], [drill]);
  assert.equal(seen.length, 2);
  assert.throws(() => letGo(s, seen, [{ ...small, mark: "m2" }], [drill]), Refused);
  assert.throws(() => letGo(s, [], [], []), Refused);
  letGo(s, seen, [small], [drill]);
  letGo(s, seen, [small], [drill], { now: new Date(Date.now() + 5) });
  assert.equal(Object.keys(s.all("releases")).length, 1);
  assert.match(handing(s.read(), [small]).words, /^- reading:b \(`reading:b` as of `m1`\): automatic; route automatic; A small correction\.$/m);
});

test("a group goes online only when it was marked, as it was then", (t) => {
  const s = desk(t), near = { id: "entries:ring-near", mark: "0123456789", title: "Near rings", why: "Each has its certificate." }, site = { ...near, id: "site:web", title: "The site" }, groups = [near, site];
  assert.throws(() => letGo(s, [], [], [], { groups }), Refused);
  assert.throws(() => letGo(s, [], [], [], { groups, chosen: [{ id: near.id, mark: "old" }] }), Refused);
  letGo(s, [], [], [], { groups, chosen: [near] });
  assert.deepEqual(offered(s.read(), groups).map((g) => g.given), ["marked", null]);
  // A second one marked before the hand-off joins the first.
  letGo(s, [], [], [], { groups, chosen: [site], now: new Date(Date.now() + 5) });
  const { words, names } = handing(s.read(), []);
  assert.match(words, /^- Near rings \(`entries:ring-near` as of `0123456789`\): automatic; route automatic$/m);
  assert.match(words, /`site:web`/);
  assert.equal(names.releases.length, 1);
  assert.equal(offered(s.read(), [{ ...near, mark: "changed" }])[0].given, null);
});

test("a text waits for what it links to, also through another one", () => {
  const list = [{ id: "reading:a", needs: ["reading:b"] }, { id: "reading:b", needs: ["reading:a", "entries:x"] }, { id: "reading:c", needs: ["reading:d"] }, { id: "reading:e" }];
  assert.deepEqual(waits(list, [{ id: "entries:x", given: null }]), { "reading:a": ["entries:x"], "reading:b": ["entries:x"], "reading:c": ["reading:d"] });
  assert.deepEqual(waits(list, [{ id: "entries:x", given: "marked" }]), { "reading:c": ["reading:d"] });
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

test("the hourly limit of GitHub is not taken for a lost sign-in", () => {
  assert.match(barred("gh: API rate limit exceeded for user ID 1. (HTTP 403)"), /hourly limit/);
  assert.match(barred("gh: Bad credentials (HTTP 401)"), /gh auth login/);
  assert.match(barred("error connecting to api.github.com"), /does not answer/);
  assert.match(barred("gh: You have exceeded a secondary rate limit. (HTTP 403)"), /short pause/);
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
  assert.deepEqual(await names("> site@0 build\n> node web/parts.tsx\n\nfile:///x/web/Live.tsx:3\nTypeError: no\n    at file:///x/web/Live.tsx:3:9\n    at file:///x/web/parts.tsx:9:1\n"), [1]);
  // The type checker runs inside `web` and leaves that out of the names.
  assert.deepEqual(await names("parts.tsx(65,7): error TS2304: Cannot find name 'bounds'.\nFailed to type check.\n"), [2]);
});

test("what lies beyond mathematics needs no review by Astra, and never enters a release by itself", (t) => {
  const s = desk(t), own = { ...text, id: "reading:dev.phil.a", beyond: "Philosophy", review: "unread", house: false, ready: false, asked: true, route: "yours" };
  assert.deepEqual(checks(own).lacks, []);
  assert.equal(checks(own).astra.state, "none");
  decide(s, own, "approve");
  assert.equal(standing(own, s.read()), "approved");
  assert.deepEqual(release(s.read(), [own]), []);
  assert.equal(passes({ ...own, ready: true }, s.read(), [own]), null);
  assert.match(handing(s.read(), [own]).words, /Philosophy: my judgement/);
  // Its mathematics still needs certificates.
  assert.equal(checks({ ...own, lean: { claims: 1, open: 1 } }).lacks.length, 1);
});

test("an approval stays while a text waits for proofs, and does not let it go online", (t) => {
  const s = desk(t);
  decide(s, { ...text, ready: true }, "approve");
  const held = { ...text, ready: false, rests: "It takes something on trust.", trust: ["On trust: …"] };
  assert.equal(standing(held, s.read()), "approved");
  assert.deepEqual(release(s.read(), [held]), []);
  assert.throws(() => decide(s, held, "approve"), Refused);
  assert.deepEqual(release(s.read(), [{ ...text, ready: true }]).map((r) => r.id), [text.id]);
});

test("two branches that add a rule to a style sheet at the same place both keep theirs, whole", () => {
  const top = ".top {\n  color: red;\n}\n", end = ".pin {\n  height: 100%;\n}\n";
  const one = ".a .top {\n  --sign: var(--c);\n}\n", other = ".b .top,\n.c .top {\n  --sign: var(--c);\n}\n";
  assert.equal(both(top + end, top + one + end, top + other + end), top + one + other + end);
  const narrow = (rule) => `@media (max-width: ${rule.length}px) {\n${rule}}\n`;
  const joined = both(top, top + narrow(one), top + narrow(other));
  assert.ok(closed(joined));
  assert.equal(joined, top + narrow(one) + narrow(other));
  // Two changes inside one block are both kept.
  const block = (a, b) => `@media print {\n  .x { top: ${a}; }\n  .m { top: 0; }\n  .y { top: ${b}; }\n}\n`;
  assert.equal(both(block(1, 1), block(2, 1), block(1, 2)), block(2, 2));
});

test("brackets in comments and strings of a style sheet do not count", () => {
  assert.equal(closed('/* { */ .a::before { content: "}{"; }'), true);
  assert.equal(closed(".a { .b { }"), false);
  assert.equal(closed("} .a {"), false);
  assert.equal(lines("/* one */\n.a,\n.b {\n  top: 0;\n}\n", false).split("\n").length, 3);
});

test("a hand-off names the versions it was made from, and again.mjs reads them", () => {
  const folder = mkdtempSync(join(tmpdir(), "desk-"));
  const store = new Store(folder), sha = (c) => c.repeat(40), group = { id: "entries:grp.a", mark: "g1", title: "Groups" };
  const made = { online: sha("a"), main: sha("b"), base: sha("c"), root: sha("d"), heads: [sha("e"), sha("f")] };
  letGo(store, [], [], [], { groups: [group], chosen: [group], made });
  const words = handing(store.read(), []).words;
  assert.deepEqual(read(words), { ...made, heads: ["e".repeat(12), "f".repeat(12)] });
  assert.throws(() => read("## Release approved"), /does not say/);
  rmSync(folder, { recursive: true });
});

test("while GitHub's hourly limit is reached, git alone says what is there", () => {
  const last = { newest: 7, pulls: [{ n: 3, branch: "claude/a", base: "main", sha: "a1", draft: true, title: "A" }, { n: 5, branch: "claude/gone", base: "main", sha: "g1", draft: false, title: "Gone" }] };
  const refs = ["a2\trefs/heads/claude/a", "m1\trefs/heads/main", "n1\trefs/heads/claude/new", "c1\trefs/heads/codex/x", "o1\trefs/heads/claude/old", "a2\trefs/pull/3/head", "g1\trefs/pull/5/head", "o1\trefs/pull/6/head", "n1\trefs/pull/8/head", "c1\trefs/pull/9/head", "m1\trefs/pull/10/head"].join("\n");
  assert.deepEqual(fromGit(last, refs).map((p) => [p.n, p.sha, p.title]), [[3, "a2", "A"], [8, "n1", "Pull request 8"]]);
});

test("a shared rename beside a new import keeps that import in the preview and hand-off", (t) => {
  const cwd = mkdtempSync(join(tmpdir(), "desk-merge-"));
  t.after(() => rmSync(cwd, { recursive: true }));
  const git = (...args) => execFileSync("git", ["-c", "user.name=Desk", "-c", "user.email=desk@localhost", "-c", "commit.gpgsign=false", ...args], { cwd, encoding: "utf8" }).trim();
  git("init", "-q", "-b", "base");
  const file = "web/lib/views/data.ts";
  mkdirSync(join(cwd, "web/lib/views"), { recursive: true });
  const put = (text) => {
    writeFileSync(join(cwd, file), text);
    git("add", file);
    git("commit", "-qm", "views");
  };
  const old = 'import { loadAtom } from "../repo";\nimport { familyTitle, subjectOf } from "../subjects";\n\nconst x = home(id);\nfunction home() {}\n';
  const renamed = old.replace("subjectOf", "subjectOfFamily");
  const moved = renamed.replace("loadAtom", "home, loadAtom").replace("function home() {}\n", "");
  put(old);
  git("checkout", "-qb", "working");
  put(moved);
  git("checkout", "-q", "base");
  put(renamed);
  for (const preview of [true, false]) {
    const tree = git(...mergeOptions(join(cwd, "attributes"), preview), "merge-tree", "--write-tree", "-X", "theirs", "working", "base");
    assert.equal(git("show", tree + ":" + file), moved.trim());
  }
});

test("an import that one side needs is put back when the other side's imports replace it", () => {
  const ours = 'import { a } from "./a";\nimport { onSite, type Key } from "./keys";\n\nexport const f = (k: Key) => onSite(k) && a;\n';
  const theirs = 'import { a } from "./a";\nimport { b } from "./b";\n\nexport const f = a;\nexport const g = b;\n';
  const joinedText = 'import { a } from "./a";\nimport { b } from "./b";\n\nexport const f = (k: Key) => onSite(k) && a;\nexport const g = b;\n';
  assert.equal(whole(joinedText, [theirs, ours]), 'import { onSite } from "./keys";\nimport { type Key } from "./keys";\n' + joinedText);
  // Here the newer side dropped the import and made the thing itself.
  const own = 'import { b } from "./b";\n\nconst onSite = () => b;\nexport const f = onSite;\n';
  assert.equal(whole(own, [own, ours]), own);
});

test("a function that two branches add at different places stands there once, as the newer side has it", () => {
  const f = "/** One. */\nfunction one(x: number) {\n  return { x };\n}\n", rest = "const two = 2;\n\nexport function three() {\n  return one(two);\n}\n";
  assert.equal(once(`${f}\n${rest}\n${f}`, `${f}\n${rest}`), `${f}\n${rest}\n`);
  const newer = f.replace("{ x }", "{ x, two }");
  assert.equal(once(`${f}\n${rest}\n${newer}`, `${rest}\n${newer}`), `${rest}\n${newer}`);
  assert.equal(once(rest, rest), rest);
  // Overloads of a type and a function of the same name inside others are left alone.
  const inner = "function a() {\n  const b = 1;\n  return b;\n}\n\nfunction c() {\n  const b = 2;\n  return b;\n}\n";
  assert.equal(once(inner, inner), inner);
});

test("what is still to verify: matters, faults that are not online, and what the next release mends", (t) => {
  const s = desk(t), row = (more) => ({ id: "reading:dev.a.b", title: "A", subject: "Groups", path: "/read/dev.a.b", astra: "settled", open: 0, drills: 0, nolist: false, bare: [], trust: [], papers: [], asks: 0, said: "one", ...more });
  const see = (more, then) => register({ texts: [{ ...row(more), ...(then && { then: { ...row(then) } }) }], entries: [] }, s.read()).texts[0];
  assert.deepEqual([see({}).gaps, see({}).state], [[], "clear"]);
  assert.deepEqual([see({ open: 2, bare: ["x.y"] }).words, see({ open: 2 }).state], [["2 claims without a proof in Lean", "1 library entry without a proof in Lean"], "proofs"]);
  const half = see({ astra: "known", open: 1 }, { astra: "talk", open: 0 });
  assert.deepEqual([half.gaps, half.mends, half.left], [["known", "open"], ["known", "open"], 1]);
  assert.equal(see({ astra: "never" }, { astra: "settled" }).left, 0);
  s.put("matters", "preprint", { texts: [text.id], say: "Reports a preprint." });
  s.put("matters", "tools", { texts: [text.id], elsewhere: true, reviews: { [text.id]: "one" } });
  assert.deepEqual([see({ astra: "known" }).gaps, see({}).state], [["matter"], "proofs"]);
  s.put("wishes", "matter.preprint", { wish: "settled", title: "A", at, about: "Reports a preprint." });
  assert.deepEqual(see({ astra: "known" }).gaps, []);
  s.put("wishes", text.id, { wish: "first", title: "A", at });
  assert.equal(see({ open: 1 }).wish.wish, "first");
  const { words, names } = handing(s.read(), []);
  assert.match(words, /## To verify first[^]*reading:dev\.a\.b[^]*## Matters I have settled[^]*`preprint`/);
  assert.deepEqual(names.wishes.sort(), ["matter.preprint", text.id]);
  assert.deepEqual(numbers({ texts: [see({}), see({ astra: "never" })], entries: [1] }), { texts: 2, clear: 1, proofs: 0, again: 0, never: 1, known: 0, entries: 1 });
  assert.deepEqual(dated([{ day: "a", clear: 1 }, { day: "b", clear: 2 }], { clear: 3 }, "b"), [{ day: "a", clear: 1 }, { day: "b", clear: 3 }]);
});

test("branches are merged among git's objects as in a checkout, and only what is new is merged again", async (t) => {
  const repo = mkdtempSync(join(tmpdir(), "desk-"));
  t.after(() => rmSync(repo, { recursive: true }));
  const git = (...args) => execFileSync("git", ["-C", repo, "-c", "user.name=t", "-c", "user.email=t@localhost", "-c", "commit.gpgsign=false", ...args], { encoding: "utf8" }).trim();
  const put = (branch, from, files) => {
    git("checkout", "-q", ...(from ? ["-B", branch, from] : ["--orphan", branch]));
    for (const [name, words] of Object.entries(files)) words === null ? git("rm", "-q", name) : (writeFileSync(join(repo, name), words), git("add", name));
    git("commit", "-qm", branch);
  };
  git("init", "-q");
  put("base", null, { a: "1\n2\n3\n", b: "b\n", "with space": "x\n" });
  put("one", "base", { a: "one\n2\n3\n", "with space": null });
  put("two", "base", { a: "two\n2\n3\n", "with space": "two\n", new: "2\n" });
  put("three", "base", { b: null });
  const known = join(repo, ".git", "merges.json"), seen = [];
  const merge = (branches) => { seen.length = 0; return together(repo, "base", branches, [], { known, tell: (i) => seen.push(i) }); };
  const head = await merge(["base", "one", "two"]), show = (name, at = head) => git("show", `${at}:${name}`);
  assert.deepEqual([show("a"), show("with space"), show("new"), seen], ["two\n2\n3", "two", "2", [2, 3]]);
  assert.equal(git("rev-list", "--first-parent", "--count", `base..${head}`), "2");
  const more = await merge(["base", "one", "two", "three"]);
  assert.deepEqual([seen, git("rev-parse", `${more}^1`)], [[4], head]);
  assert.throws(() => git("cat-file", "-e", `${more}:b`));
  writeFileSync(known, "{"); // half written: everything is merged again
  assert.equal(git("rev-parse", `${await merge(["base", "one", "two"])}^{tree}`), git("rev-parse", `${head}^{tree}`));
});

test("what the whole site shares counts as it is merged, what belongs to a text as its pull request has it", () => {
  for (const path of ["web/lib/treatises.ts", "web/app/way/works.js", "web/components/Moving.tsx", "web/components/study/Board.tsx"]) assert.equal(shared(path), true, path);
  for (const path of ["web/components/study/hands/a/b.tsx", "web/components/study/objects.tsx", "web/components/days/stories/Pair.tsx", "web/lib/days/days.ts", "web/scenes/index.js"]) assert.equal(shared(path), false, path);
});

test("a copy that a side has itself stays, and so does a type that shares a name with a value", () => {
  const flush = "class A {\nloop() {\nconst P = 1;\n}\nladder() {\nconst P = 2;\n}\n}\n";
  assert.equal(once(flush, flush, flush), flush);
  const both = "export const Kind = 1;\nexport type Kind = string;\n";
  assert.equal(once(both, both, "export const Kind = 1;\n"), both);
});

test("in shared code the working branch counts, then the newest pull request; what gave way is named", async () => {
  const repo = mkdtempSync(join(tmpdir(), "desk-shared-")), git = (...a) => execFileSync("git", ["-C", repo, "-c", "user.name=x", "-c", "user.email=x@y", ...a], { encoding: "utf8" }).trim();
  const put = (f, t) => { mkdirSync(dirname(join(repo, f)), { recursive: true }); writeFileSync(join(repo, f), t); git("add", "-A"); };
  const rows = (a, b) => `const a = ${a};\n\n\n\n\nconst b = ${b};\n`;
  git("init", "-q", "-b", "base");
  put("web/lib/a.ts", rows(0, 0)); put("web/lib/gone.ts", "const x = 0;\n"); put("web/lib/kept.ts", "const y = 0;\n"); git("commit", "-qm", "0");
  const branch = (name, ...files) => { git("checkout", "-q", "-b", name, git("rev-list", "--max-parents=0", "base")); for (const [f, t] of files) t === null ? git("rm", "-q", f) : put(f, t); git("commit", "-qm", name); git("checkout", "-q", "base"); };
  branch("draft", ["web/lib/a.ts", rows(1, 1)]);
  branch("later", ["web/lib/a.ts", rows(2, 2)], ["web/lib/gone.ts", "const x = 9;\n"], ["web/lib/kept.ts", null]);
  put("web/lib/a.ts", rows("merged", 0)); git("rm", "-q", "web/lib/gone.ts"); put("web/lib/kept.ts", "const y = 1;\n"); git("commit", "-qm", "1");
  const lost = [], known = join(repo, ".git", "known"), options = mergeOptions(join(repo, ".git", "unions"), true);
  const join2 = () => together(repo, "base", ["draft", "later"], options, { known, lost: (b, files) => lost.push([b, files]) });
  const head = await join2(), show = (f) => git("show", `${head}:${f}`);
  assert.equal(show("web/lib/a.ts"), rows("merged", 2).trim());
  assert.equal(show("web/lib/kept.ts"), "const y = 1;");
  assert.throws(() => execFileSync("git", ["-C", repo, "cat-file", "-e", `${head}:web/lib/gone.ts`], { stdio: "pipe" }));
  const told = [["draft", ["web/lib/a.ts"]], ["later", ["web/lib/a.ts", "web/lib/gone.ts", "web/lib/kept.ts"]]];
  assert.deepEqual(lost, told);
  lost.length = 0;
  assert.equal(await join2(), head);
  assert.deepEqual(lost, told, "also when the merges are remembered");
  lost.length = 0;
  put("web/components/study/objects.tsx", ""); git("commit", "-qm", "2"); // the older way reads this list
  const site = `${repo}-site`;
  git("worktree", "add", "-q", "--detach", site, "base");
  await oneByOne(site, checkout(site), ["draft", "later"], options, () => {}, (b, files) => lost.push([b, files]));
  for (const f of ["web/lib/a.ts", "web/lib/kept.ts"]) assert.equal(git("-C", site, "show", `HEAD:${f}`), show(f), "an older git gives the same");
  assert.equal(git("-C", site, "ls-files", "web/lib/gone.ts"), "");
  assert.deepEqual(lost, told);
});

test("a pull request on top of another corrects what that one adds to shared code", async () => {
  const repo = mkdtempSync(join(tmpdir(), "desk-stack-")), git = (...a) => execFileSync("git", ["-C", repo, "-c", "user.name=x", "-c", "user.email=x@y", ...a], { encoding: "utf8" }).trim();
  const put = (t) => { mkdirSync(join(repo, "web/lib"), { recursive: true }); writeFileSync(join(repo, "web/lib/a.ts"), t); git("add", "-A"); git("commit", "-qm", "x"); };
  git("init", "-q", "-b", "base"); put("const a = 0;\n");
  git("checkout", "-q", "-b", "below"); put("const a = 0;\nconst f = 1;\n");
  git("checkout", "-q", "-b", "above"); put("const a = 0;\nconst f = 2;\n");
  const lost = [], head = await together(repo, "base", ["below", "above"], mergeOptions(join(repo, ".git", "unions"), true), { lost: (b) => lost.push(b) });
  assert.equal(git("show", `${head}:web/lib/a.ts`), "const a = 0;\nconst f = 2;");
  assert.deepEqual(lost, []);
});

test("faults that are elsewhere are forgiven for the review that was looked at, and for no later one", () => {
  const row = (said) => ({ texts: [{ id: "reading:x", title: "x", astra: "known", said, open: 0, drills: 0, nolist: false, bare: [], trust: [], papers: [], asks: 0 }], entries: [] });
  const kept = { matters: { m: { texts: ["reading:x"], elsewhere: true, reviews: { "reading:x": "one" } } }, wishes: {} };
  assert.equal(register(row("one"), kept).texts[0].state, "clear");
  assert.equal(register(row("two"), kept).texts[0].state, "known");
});
