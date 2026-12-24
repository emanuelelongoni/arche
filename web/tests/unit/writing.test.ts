import assert from "node:assert/strict";
import { test } from "node:test";
import { boundsOf, outline } from "../../lib/study/ink.ts";
import { boardSpace, type Matrix } from "../../lib/study/space.ts";
import { asTyped, COMMON, FORMS, hasMath, KEYBOARD, piecesOf, pieceToHtml, signsIn, wordsToHtml } from "../../lib/study/words.ts";

test("a stroke has an outline, and strokes have bounds", () => {
  assert.match(outline([[0, 0, 0.5], [10, 3, 0.6], [20, 0, 0.7]], 2.6), /^M[-\d.]+ [-\d.]+Q.*Z$/);
  assert.equal(boundsOf([]), null);
  assert.deepEqual(boundsOf([{ pts: [[1, 2, 0.5], [4, 8, 0.5]] }, { pts: [[-1, 3, 0.5]] }]), { x: -1, y: 2, w: 5, h: 6 });
});

test("zooming a whiteboard keeps the point under the fingers, and has limits", () => {
  const view: Matrix = { x: 100, y: 50, k: 1 };
  const space = boardSpace({ getBoundingClientRect: () => ({ left: 10, top: 20 }) } as HTMLElement, view, () => {});
  const under = () => [(300 - 10 - view.x) / view.k, (400 - 20 - view.y) / view.k];
  const before = under();
  space.zoom!(300, 400, 2.5);
  assert.equal(view.k, 2.5);
  under().forEach((v, i) => assert.ok(Math.abs(v - before[i]) < 1e-9));
  space.zoom!(300, 400, 1000);
  assert.equal(view.k, 6);
  space.zoom!(300, 400, 1e-9);
  assert.equal(view.k, 0.08);
});

test("names become signs as one types, but not between dollars", () => {
  assert.deepEqual(asTyped("x \\in ", 6), { text: "x ∈ ", caret: 4 });
  assert.equal(asTyped("$x \\in ", 7), null);
});

test("typed text is set as mathematics and cannot carry markup", () => {
  assert.ok(hasMath("Let $x \\in G$."));
  assert.ok(!hasMath("Only words here"));
  const html = wordsToHtml('<img src=x onerror="alert(1)"> $\\href{javascript:alert(1)}{x}$');
  assert.ok(!html.includes("<img"));
  assert.ok(!/href="javascript/.test(html));
});

test("mathematics is found where it stands, marked or not", () => {
  const text = "Let h ∈ H, so $h^{-1}k$.\n\n\\[x\\] and $y";
  assert.deepEqual(piecesOf(text).map((p) => [text.slice(p.from, p.to), p.display]), [["h ∈ H", false], ["$h^{-1}k$", false], ["\\[x\\]", true]]);
});

test("every sign and form of the keyboard can be set", () => {
  for (const tex of [...COMMON, ...KEYBOARD.flatMap(([, s]) => s), ...FORMS.map((f) => f.show)]) assert.ok(pieceToHtml({ tex, display: false }), tex);
  assert.equal(pieceToHtml({ tex: "\\frac{", display: false }), null);
});

test("the signs of a question are found in it", () => {
  assert.deepEqual(signsIn("Let $H \\le G$, $g \\in G$, $gHg^{-1}$ and $\\mathbb{Z}/n$"), ["∈", "≤", "ℤ", "⁻¹"]);
});

test("no formula breaks the page or outgrows it", () => {
  const nested = (n: number) => `$${"{".repeat(n)}x${"}".repeat(n)}$`;
  for (const s of [nested(500), nested(2400), nested(3000), "$\\def\\a{\\a\\a}\\a$"]) assert.ok(wordsToHtml(s).startsWith("<p>"));
  assert.ok(wordsToHtml(`$${"<b>".repeat(2000)}$`).includes("&lt;b&gt;"));
  const wide = wordsToHtml("$\\rule{100000em}{1em}$").replace(/<annotation[\s\S]*?<\/annotation>/g, "");
  assert.ok(Math.max(...[...wide.matchAll(/([\d.]+)em/g)].map((m) => Number(m[1]))) <= 20);
});

test("a long word does not stop the page", () => {
  const t = performance.now();
  wordsToHtml(`${"a".repeat(3000)}#`);
  assert.ok(performance.now() - t < 500);
});
