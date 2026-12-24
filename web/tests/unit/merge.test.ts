import assert from "node:assert/strict";
import { test } from "node:test";
import { merge, sameWork } from "../../lib/study/backup.ts";
import type { Paper, Stroke, Thing } from "../../lib/study/store.ts";

const stroke = (id: string, x = 0): Stroke => ({ id, at: "P1", tool: "pen", ink: "ink", size: 2.6, pts: [[x, 0, 0.5]] });
const note = (id: string, source: string): Thing => ({ id, at: "", x: 1, y: 2, type: "text", source, hand: null });
const paper = (changed: number, more: Partial<Paper> = {}): Paper => ({ v: 1, id: "page:/a", title: "T", strokes: [], things: [], made: 1, changed, ...more });
const ids = (p: Paper) => p.strokes.map((s) => s.id).sort();
const texts = (p: Paper) => p.things.map((t) => (t.type === "text" ? t.source : "")).sort();
/** Both devices have to come to the same, whichever of them puts the two together. */
const bothWays = (base: Paper | undefined, a: Paper, b: Paper) => {
  const [x, y] = [merge(base, a, b), merge(base, b, a)];
  assert.ok(x.length === y.length && x.every((p, i) => sameWork(p, y[i])));
  return x;
};

test("what either side drew stays, and what either side rubbed out goes", () => {
  const base = paper(1, { strokes: [stroke("s1"), stroke("s2"), stroke("s3")] });
  const [p] = bothWays(base, paper(5, { strokes: [stroke("s2"), stroke("s3"), stroke("a")] }), paper(6, { strokes: [stroke("s1"), stroke("s3"), stroke("b")] }));
  assert.deepEqual(ids(p), ["a", "b", "s3"]);
});

test("what one side took away and the other changed stays", () => {
  const base = paper(1, { things: [note("n", "old")] });
  const [p] = bothWays(base, paper(6), paper(5, { things: [note("n", "new")] }));
  assert.deepEqual(texts(p), ["new"]);
});

test("a text changed on one side only is that one, also when the other side is later", () => {
  const base = paper(1, { title: "T", things: [note("n", "old")] });
  const [p] = bothWays(base, paper(5, { title: "Name", things: [note("n", "new")] }), paper(9, { things: [note("n", "old")], strokes: [stroke("s")] }));
  assert.deepEqual([texts(p), p.title, ids(p)], [["new"], "Name", ["s"]]);
});

test("a text changed on both sides is there twice", () => {
  const [p] = bothWays(paper(1, { things: [note("n", "old")] }), paper(5, { things: [note("n", "one")] }), paper(6, { things: [note("n", "two")] }));
  assert.deepEqual(texts(p), ["one", "two"]);
});

test("an answer changed on one side is that one, emptied is empty, and of two different ones none is lost", () => {
  const with_ = (changed: number, source: string) => paper(changed, { answer: { source, hand: null } });
  assert.equal(bothWays(with_(1, "old"), with_(5, "new"), with_(9, "old"))[0].answer?.source, "new");
  assert.equal(bothWays(with_(1, "old"), with_(5, ""), with_(9, "old"))[0].answer?.source, "");
  const [p, other] = bothWays(with_(1, "old"), with_(5, "one"), with_(9, "two"));
  assert.equal(p.answer?.source, "two");
  assert.deepEqual(texts(other), ["one"]);
});
