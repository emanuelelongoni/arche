import assert from "node:assert/strict";
import { test } from "node:test";
import { back, checkedText, doStep, inWords, isRead, linesFrom, linesWith, nameOf, renew, room, rowsOf, type Said } from "../../lib/handwriting/lines.ts";
import { sizeOf } from "../../lib/handwriting/transcribe.ts";
import { fromFile, merge, toFile, VERSION } from "../../lib/study/backup.ts";
import type { Hand, Paper, Pt } from "../../lib/study/store.ts";

/** A letter as tall as h, with its middle at y. */
const letter = (x: number, y: number, h = 24): Pt[] => [[x, y - h / 2, 0.5], [x + 10, y, 0.5], [x, y + h / 2, 0.5]];
const bar = (x: number, y: number, w = 14): Pt[] => [[x, y, 0.5], [x + w, y, 0.5]];
const row = (y: number) => [letter(20, y), letter(50, y + 3), letter(80, y - 2)];
const said = (rows: number[], text: string, more: Partial<Said> = {}): Said => ({ rows, text, unsure: false, other: "", ...more });
const hand = (strokes: Pt[][], more: Partial<Hand> = {}): Hand => ({ strokes, width: 640, height: 220, ...more });
const readAs = (h: Hand, texts: string[], checked = true): Hand => ({ ...h, read: { checked, lines: linesFrom(rowsOf(h.strokes), texts.map((t, i) => said([i + 1], t))) } });

test("strokes fall into rows whatever the order they were written in", () => {
  const [a, b, c] = [row(40), row(90), row(140)];
  const dot = bar(52, 24, 2);
  const equals = [bar(110, 87), bar(110, 93)];
  const rows = rowsOf([...c, equals[1], ...a, dot, ...b, equals[0]]);
  assert.deepEqual(rows.map((r) => r.length), [4, 5, 3]);
  assert.ok(rows[0].includes(dot) && rows[1].includes(equals[0]) && rows[1].includes(equals[1]));
  assert.deepEqual(rowsOf([]), []);
  assert.equal(rowsOf([dot]).length, 1);
});

test("every row ends in one line, whatever the model says of them", () => {
  const rows = [row(40), row(90), row(140), row(190)];
  const lines = linesFrom(rows, [said([2, 3], "$\\frac{a}{b}$"), said([1], "Let"), said([3, 9, 0], "more"), said([], "stray"), said([], " ")]);
  assert.deepEqual(lines.map((l) => [l.text, l.ink.length, l.unsure]), [["Let\nstray", 3, true], ["$\\frac{a}{b}$\nmore", 6, false], ["", 3, true]]);
  assert.deepEqual(lines.flatMap((l) => l.ink).sort(), rows.flat().map(nameOf).sort());
  // Two lines joined by a third.
  assert.equal(linesFrom(rows, [said([1], "a"), said([2], "b"), said([1, 2, 3, 4], "c")]).length, 1);
  assert.equal(linesFrom(rows, [said([1], "same", { unsure: true, other: "same" })])[0].other, "");
});

test("a reading holds only for the ink it was made from, and only once it is confirmed", () => {
  const h = readAs(hand([...row(40), ...row(90)]), ["one", "two"]);
  assert.equal(checkedText(h), "one\ntwo");
  assert.equal(inWords({ source: " typed ", hand: h }), "typed\n\none\ntwo");
  assert.equal(inWords({ source: " typed ", hand: null }), " typed ");
  assert.equal(checkedText({ ...h, read: { ...h.read!, checked: false } }), "");
  for (const other of [h.strokes.slice(1), [...h.strokes, letter(110, 90)]]) assert.equal(isRead({ ...h, strokes: other }), false);
  assert.equal(isRead(hand([])), false);
});

test("what the reader put right stays when other lines are read again", () => {
  const h = readAs(hand([...row(40), ...row(90)]), ["one", "two"]);
  h.read!.lines[0].text = "One!";
  const more = [...h.strokes, ...row(140)];
  const again = renew(h.read, linesFrom(rowsOf(more), [said([1], "one"), said([2], "2"), said([3], "three")]));
  assert.deepEqual(again.lines.map((l) => l.text), ["One!", "two", "three"]);
  assert.equal(again.checked, false);
  // Not looked at yet: only what was changed by hand stays.
  const loose = renew({ ...h.read!, checked: false }, linesFrom(rowsOf(h.strokes), [said([1], "one"), said([2], "2")]));
  assert.deepEqual(loose.lines.map((l) => l.text), ["One!", "2"]);
});

test("a passage leads to the lines it stands in", () => {
  const h = readAs(hand([...row(40), ...row(90), ...row(140)]), ["In $G$ every", "element  has order", "two"]);
  const at = (q: string) => linesWith(h, q).map((l) => h.read!.lines.indexOf(l));
  assert.deepEqual(at("element has"), [1]);
  assert.deepEqual(at("every\nelement has"), [0, 1]);
  assert.deepEqual(at("nowhere"), []);
  assert.deepEqual(at(""), []);
});

test("room is made between rows, and undone, and the reading goes along", () => {
  const h = readAs(hand([...row(40), ...row(90)]), ["one", "two"]);
  const s = room(h, 65, 88);
  const wider = doStep(h, s);
  assert.deepEqual(rowsOf(wider.strokes).map((r) => r[0][1][1]), [38, 176]);
  assert.equal(checkedText(wider), "one\ntwo");
  const same = doStep(wider, back(s));
  assert.deepEqual(same.strokes.map(nameOf).sort(), h.strokes.map(nameOf).sort());
  assert.equal(checkedText(same), "one\ntwo");
});

test("undoing takes back one's own stroke and leaves what came from elsewhere", () => {
  const [a, b, c] = row(40);
  const s = { add: [b], cut: [] };
  const h = doStep(hand([a]), s);
  assert.deepEqual(doStep({ ...h, strokes: [...h.strokes, c] }, back(s)).strokes, [a, c]);
  assert.equal(doStep(h, s).strokes.length, 2);
});

test("a reading is copied and synced with its ink, and a damaged one costs no ink", () => {
  const h = readAs(hand(row(40)), ["one"]);
  const paper = (hand: Hand, changed: number): Paper => ({ v: VERSION, id: "answer:x", title: "T", strokes: [], things: [], answer: { source: "", hand }, made: 1, changed });
  assert.deepEqual(fromFile(toFile([paper(h, 1)])), { papers: [paper(h, 1)], lost: 0 });
  const bad = { ...h, read: { checked: true, lines: [{ ink: "no" }] } } as unknown as Hand;
  assert.deepEqual(fromFile(toFile([paper(bad, 1)])), { papers: [paper(hand(row(40)), 1)], lost: 0 });
  const plain = paper(hand(row(40)), 1);
  // Read on one device while the other changed nothing in the answer: the reading stays, and nothing is taken for a second solution.
  for (const [mine, theirs] of [[paper(h, 5), paper(hand(row(40)), 9)], [paper(hand(row(40)), 9), paper(h, 5)]]) {
    const out = merge(plain, mine, theirs);
    assert.equal(out.length, 1);
    assert.deepEqual(out[0].answer!.hand!.read, h.read);
  }
});

test("only a PNG has a size", () => {
  const png = "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR42mNk+M9QDwADhgGAWjR9awAAAABJRU5ErkJggg==";
  assert.deepEqual(sizeOf(png), [1, 1]);
  for (const x of ["", "abc", "<svg>", png.slice(4)]) assert.equal(sizeOf(x), null);
});
