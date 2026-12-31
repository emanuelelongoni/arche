import assert from "node:assert/strict";
import { test } from "node:test";
import { fromFile, join, merge, toFile, upgrade, VERSION, type Read } from "../../lib/study/backup.ts";
import type { Paper, Stroke, Thing } from "../../lib/study/store.ts";

const stroke = (id: string, x = 0): Stroke => ({ id, at: "P1", quote: "Let G be", tool: "pen", ink: "ink", size: 2.6, pts: [[x, 0, 0.5], [x + 5, 5, 0.7]] });
const note = (id: string, source: string): Thing => ({ id, at: "", x: 1, y: 2, type: "text", source, hand: null });
const paper = (id: string, more: Partial<Paper> = {}): Paper => ({ v: VERSION, id, title: "T", strokes: [], things: [], made: 1, changed: 10, ...more });
const papersOf = (r: Read) => ("papers" in r ? r.papers : assert.fail(r.fault));

const everything = [
  paper("page:/read/a", { strokes: [stroke("s1")], things: [note("n1", "$x$"), { id: "b", at: "P1", x: 0, y: 0, type: "board", board: "board:w1" }] }),
  paper("board:w1", { parent: "board:w2", strokes: [stroke("s2")], things: [{ id: "l", at: "", x: 0, y: 0, type: "link", href: "/atom/grp.x", title: "X", kind: "Statement" }, { id: "o", at: "", x: 0, y: 0, type: "object", name: "pairs", state: { n: 3 } }] }),
  paper("answer:grp.x.check", { answer: { source: "By Lagrange.", hand: { strokes: [[[1, 2, 0.5]]], width: 640, height: 220 } } }),
  paper("answer:dev.grp.x/drill-3.n-12", { ask: { page: "/read/dev.grp.x", size: "line", question: "Find $|G|$." }, answer: { source: "12", hand: null } }),
  paper("kept:/read/a", { kind: "Reading" }),
];

test("a copy read again is what was written", () => {
  assert.deepEqual(fromFile(toFile(everything)), { papers: everything, lost: 0 });
});

test("empty pages and solutions are left out, empty whiteboards and kept places are not", () => {
  const read = papersOf(fromFile(toFile([paper("page:/"), paper("answer:x", { answer: { source: " ", hand: null } }), paper("board:new"), paper("kept:/read/a")])));
  assert.deepEqual(read.map((p) => p.id), ["board:new", "kept:/read/a"]);
});

test("a record from before versions becomes one of this version and loses nothing", () => {
  const { v: _, ...old } = everything[0];
  assert.deepEqual(upgrade(old), everything[0]);
  assert.deepEqual(papersOf(fromFile(JSON.stringify({ file: "arche-study", v: 1, papers: [old] }))), [everything[0]]);
});

test("a file that is not a copy, or is newer, is refused", () => {
  for (const text of ["", "no", "[]", "null", '{"papers":[]}', '{"file":"arche-study","v":1}']) assert.ok("fault" in fromFile(text), text);
  assert.match((fromFile(JSON.stringify({ file: "arche-study", v: VERSION + 1, papers: [] })) as { fault: string }).fault, /newer/);
});

test("a mark is kept with and without an anchor, and a damaged one is not", () => {
  const anchor = { kind: "Words", quote: "a subgroup $H$", before: "Let ", after: " be", way: "#top > p:nth-of-type(1)", heading: null };
  const mark = (id: string, more: object = {}) => ({ id, at: "", x: 0, y: 0, type: "mark", ink: "canopy", source: "Why?", hand: null, ...more }) as Thing;
  const good = paper("page:/a", { things: [mark("m1", { anchor }), mark("m2")] });
  assert.deepEqual(papersOf(fromFile(toFile([good]))), [good]);
  const bad = paper("page:/a", { things: [mark("m1", { anchor: { ...anchor, quote: 3 } }), mark("m2", { ink: "gold" }), mark("m3")] });
  const read = fromFile(toFile([bad])) as Extract<Read, { papers: Paper[] }>;
  assert.equal(read.lost, 2);
  assert.deepEqual(read.papers[0].things.map((t) => t.id), ["m3"]);
});

test("damaged parts are left out and counted, and links lead nowhere but this site", () => {
  const bad = paper("page:/read/a", {
    strokes: [stroke("ok"), { ...stroke("no"), pts: [[1, null, 2]] } as unknown as Stroke],
    things: ["javascript:alert(1)", "https://example.org", "//example.org", "/\\example.org", "/read/a"].map((href, i) => ({ id: `l${i}`, at: "", x: 0, y: 0, type: "link", href, title: "", kind: "" })),
  });
  const read = fromFile(toFile([bad, paper("page://example.org", { strokes: [stroke("s")] }), paper("other", { strokes: [stroke("s")] })]));
  assert.ok("papers" in read);
  assert.equal(read.lost, 7);
  assert.deepEqual(read.papers.map((p) => [p.id, p.strokes.map((s) => s.id), p.things.map((t) => t.id)]), [["page:/read/a", ["ok"], ["l4"]]]);
});

test("bringing back into an empty browser stores all of it, and a second time nothing", () => {
  assert.deepEqual(join([], everything), everything);
  assert.deepEqual(join(everything, everything), []);
});

test("strokes and things from both sides stay, and of one thing the later form", () => {
  const here = paper("page:/a", { changed: 20, title: "New", strokes: [stroke("s1"), stroke("s3")], things: [note("n", "later")] });
  const copy = paper("page:/a", { changed: 10, title: "Old", strokes: [stroke("s1"), stroke("s2")], things: [note("n", "earlier"), note("m", "gone since")] });
  for (const [a, b] of [[here, copy], [copy, here]]) {
    const [p, ...rest] = join([a], [b]);
    assert.equal(rest.length, 0);
    assert.equal(p.title, "New");
    assert.equal(p.changed, 20);
    assert.deepEqual(p.strokes.map((s) => s.id).sort(), ["s1", "s2", "s3"]);
    assert.deepEqual(p.things.map((t) => t.type === "text" && t.source).sort(), ["gone since", "later"]);
  }
});

test("two different solutions are both kept, once", () => {
  const here = paper("answer:x", { changed: 20, answer: { source: "second", hand: null } });
  const copy = paper("answer:x", { changed: 10, answer: { source: "first", hand: null } });
  const back = join([here], [copy]);
  assert.equal(back.length, 1);
  assert.match(back[0].id, /^board:other-/);
  assert.equal((back[0].things[0] as { source: string }).source, "first");
  assert.deepEqual(join([here, ...back], [copy]), []);
  // The whiteboard made so can itself be copied and read.
  assert.deepEqual(fromFile(toFile(back)), { papers: back, lost: 0 });
  // The copy may be the later one: then what was here goes on the whiteboard.
  const other = join([copy], [here]);
  assert.equal(other.find((p) => p.id === "answer:x")?.answer?.source, "second");
  assert.equal((other.find((p) => p.id !== "answer:x")?.things[0] as { source: string }).source, "first");
});

test("a solution emptied since comes back", () => {
  const [p] = join([paper("answer:x", { changed: 20, answer: { source: "", hand: null } })], [paper("answer:x", { answer: { source: "kept", hand: null } })]);
  assert.equal(p.answer?.source, "kept");
});

test("a comment by hand that two devices changed is kept in both forms, and one that was only moved is there once", () => {
  const mark = (y: number, ink: number, source = "") => ({ id: "m", at: "", x: 0, y, type: "mark", ink: "canopy", source, hand: { width: 100, height: 100, strokes: [[[ink, 1, 0.5], [ink, 9, 0.5]]] } }) as unknown as Paper["things"][number];
  const of = (changed: number, t: Paper["things"][number]) => paper("page:/x", { changed, things: [t] });
  const [p] = merge(of(1, mark(0, 1)), of(2, mark(0, 2)), of(3, mark(0, 3)));
  assert.deepEqual(p.things.map((t) => t.type === "mark" && (t.hand as unknown as { strokes: number[][][] }).strokes[0][0][0]), [3, 2]);
  assert.equal(merge(of(1, mark(0, 1)), of(2, mark(5, 1)), of(3, mark(9, 1)))[0].things.length, 1);
});
