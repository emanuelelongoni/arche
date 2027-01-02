import "../../scripts/hooks.mjs";
import assert from "node:assert/strict";
import { existsSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";

const { plus } = await import("../../lib/days/days.ts");
const { FACE_PLAN, faceOn, FACES, FIRST_FACE } = await import("../../lib/faces/faces.ts");
const chosen = (await import("../../lib/faces/make/formulas.json")).default as string[][];
const { MAKERS } = await import("../../lib/faces/make/all.ts");
const { CLAIMS } = await import("../../lib/faces/make/claims.ts");
const { says, words } = await import("../../lib/faces/make/numbers.ts");
const { SIGNS, signsIn } = await import("../../lib/faces/make/signs.ts");
const { plainText } = await import("../../lib/render.ts");
const { TOPS, under } = await import("../../lib/faces/make/descent.ts");
const counted = (await import("../../lib/faces/make/numbers.json")).default as [number, string[]][];
const { listed } = await import("../../lib/subjectKeys.ts");
const { hasAtom, hasReading, loadAtom } = await import("../../lib/repo.ts");
const made = <T>(id: keyof typeof MAKERS) => MAKERS[id]() as T;

test("each day has a face, neighbours differ, and after the last they come round", () => {
  assert.deepEqual(FACE_PLAN.slice(0, 5), ["film", "descent", "quilt", "formulas", "struck"]);
  FACE_PLAN.forEach((id, i) => {
    assert.equal(faceOn(plus(FIRST_FACE, i)).id, id);
    assert.notEqual(id, FACE_PLAN[i - 1]);
  });
  assert.equal(faceOn(plus(FIRST_FACE, FACE_PLAN.length)).id, FACE_PLAN[0]);
  assert.equal(faceOn(plus(FIRST_FACE, -1)).id, FACE_PLAN.at(-1));
});
test("each face has its component, its style and its maker", () => {
  for (const id of Object.keys(FACES)) {
    const file = path.join(import.meta.dirname, "..", "..", "components", "faces", id[0].toUpperCase() + id.slice(1));
    assert.ok(existsSync(`${file}.tsx`) && existsSync(path.join(path.dirname(file), `${id}.css`)) && id in MAKERS, id);
  }
});
test("the film has every entry once, under a number that finds it", () => {
  const { film, ...parts } = made<{ film: { rows: unknown[]; each: number } } & Record<string, [string, string, string][]>>("film");
  const all = Object.keys(parts).flatMap((_, i) => parts[`film-${i}`]);
  assert.equal(film.rows.filter((r) => typeof r === "string").length, all.length);
  assert.equal(new Set(all.map(([id]) => id)).size, all.length);
  Object.keys(parts).forEach((_, i) => i < Object.keys(parts).length - 1 && assert.equal(parts[`film-${i}`].length, film.each));
});
test("whatever an entry rests on lies below it", () => {
  // No need may be dropped because it leads back up.
  for (const top of TOPS) under(top, (from, to) => assert.fail(`${from} rests on ${to}, which rests on it: choose another proof in ALONG`));
  const list = under("nt.reciprocity.reciprocity");
  assert.ok(list.length > 20);
  assert.equal(list[0].layer, 0);
  list.forEach((e, i) => {
    for (const j of e.on) assert.ok(list[j].layer > e.layer);
    assert.ok(i === 0 || list.some((x) => x.on.includes(i)), `nothing rests on ${e.id}`);
  });
});
test("figures, formulas and false claims come from the library, and few of those chosen are missing", () => {
  const { quilt } = made<{ quilt: { reading: string; svg: string }[] }>("quilt");
  assert.ok(quilt.length > 80);
  for (const p of quilt) assert.ok(hasReading(p.reading) && !/<(?:text|script)|\bid=/.test(p.svg), p.reading);
  const { formulas } = made<{ formulas: { id: string; html: string }[] }>("formulas");
  const here = new Set(formulas.map((f) => f.id));
  assert.deepEqual(chosen.map(([id]) => id).filter((id) => !here.has(id)), []);
  for (const f of formulas) assert.ok(hasAtom(f.id) && !f.html.includes("katex-error"), f.id);
  const { struck } = made<{ struck: { id: string; html: string; why: string }[] }>("struck");
  assert.equal(struck.length, CLAIMS.length);
  for (const c of struck) assert.ok(c.html && c.why && !/<a\b/.test(c.html), c.id);
});
test("a title is under a number only if it speaks of it", () => {
  assert.deepEqual([0, 17, 27, 100, 133, 1009].map(words), ["zero", "seventeen", "twenty-seven", "one hundred", "one hundred and thirty-three", "one thousand and nine"]);
  assert.ok(says("A thousand heads", 1000) && says("At most 84(g − 1) symmetries", 84));
  assert.ok(!says("Sixty-one points", 60) && !says("Twenty-seven lines", 7) && !says("The group of order 168", 16));
  const { numbers } = made<{ numbers: { n: number; of: { id: string }[] }[] }>("numbers");
  assert.deepEqual(numbers.map((c) => [c.n, c.of.map((e) => e.id)]), counted);
  numbers.forEach((c, i) => assert.ok(i === 0 || c.n > numbers[i - 1].n, String(c.n)));
});
test("prints, the proof, the questions and the stripes are whole", () => {
  const { overprint } = made<{ overprint: { reading: string }[][] }>("overprint");
  assert.equal(overprint.length, 8);
  for (const p of overprint) assert.ok(p.length === 3 && p.every((f) => hasReading(f.reading)));
  const { line } = made<{ line: { theorem: { id: string }; proof: { id: string }; html: string } }>("line");
  assert.ok(hasAtom(line.theorem.id) && hasAtom(line.proof.id) && line.html.includes("■") && !/katex-error|<p>|\[\[/.test(line.html));
  const { spiral } = made<{ spiral: [string, string][] }>("spiral");
  assert.ok(spiral.length > 500 && new Set(spiral.map(([id]) => id)).size === spiral.length);
  for (const [id, title] of spiral) assert.ok(title.endsWith("?"), id);
  const { stripes } = made<{ stripes: { families: { name: string; many: number }[] }[] }>("stripes");
  assert.ok(stripes.length > 10);
  for (const f of stripes.flatMap((s) => s.families)) assert.ok(f.many > 0, f.name);
});
test("nothing comes from a subject that is withdrawn", () => {
  const ids = (x: unknown): string[] =>
    typeof x === "string" ? [...x.matchAll(/\/atom\/([a-z0-9.-]+)/g)].map((m) => m[1]).concat(/^(?:dev\.)?[a-z]+(?:\.[a-z0-9-]+)+$/.test(x) ? [x] : []) : x && typeof x === "object" ? Object.values(x).flatMap(ids) : [];
  for (const id of Object.keys(MAKERS) as (keyof typeof MAKERS)[]) {
    const all = ids(MAKERS[id]());
    // A family is named after its subject: grp-sylow.
    if (id === "stripes") all.push(...made<{ stripes: { families: { name: string }[] }[] }>(id).stripes.flatMap((s) => s.families.map((f) => f.name.replace("-", "."))));
    assert.ok(all.length > 0, id);
    assert.deepEqual(all.filter((a) => !listed(a.replace(/^dev\./, "").split(".")[0])), [], id);
  }
});
test("the titles of the hinge are short and plain, and each word that is offered has enough of them", () => {
  const { hinge } = made<{ hinge: { words: string[]; titles: [string, string][] } }>("hinge");
  assert.equal(hinge.words.length, 12);
  assert.ok(hinge.titles.length > 3000);
  assert.equal(new Set(hinge.titles.map(([id]) => id)).size, hinge.titles.length);
  for (const [id, title] of hinge.titles) {
    assert.ok(hasAtom(id) && title.length <= 44 && !/[$\\<>_^]/.test(title), id);
    // Word for word as in the library: no star of a C*-algebra is lost.
    assert.equal(title, loadAtom(id)!.title!.replace(/\s+/g, " ").trim().replace(/--/g, "–"), id);
  }
  for (const w of hinge.words) assert.ok(hinge.titles.filter(([, t]) => ` ${t.toLowerCase()} `.includes(` ${w} `)).length > 5, w);
});
test("plain text loses the stars of Markdown and keeps those of mathematics", () => {
  assert.equal(plainText("Every C*-algebra is an *algebra* of **operators**"), "Every C*-algebra is an algebra of operators");
  assert.equal(plainText("*Step 1.* The matrix $A^*A$ and the product $f*g$"), "Step 1. The matrix A^*A and the product f*g");
  assert.equal(plainText("* one\n* two"), "one\ntwo");
});
test("signs are counted as they stand in the formulas, and lead to entries that are written with them", () => {
  const of = signsIn("A - sign, \\in and < outside. $a \\not\\in b$ $90^\\circ$ $a \\in \\mathbb{Z}$, $x \\notin \\mathbb Z \\text{ for all - } \\infty$ and $$\\int_0^1 f - g$$");
  assert.deepEqual([of.get("\\in"), of.get("\\notin"), of.get("\\mathbb Z"), of.get("\\infty"), of.get("\\int"), of.get("-"), of.get("<"), of.get("\\circ")], [1, 1, 2, 1, 1, 1, undefined, undefined]);
  const { signs } = made<{ signs: { sign: string; name: string; many: number; of: [string, string][] }[] }>("signs");
  assert.ok(signs.length > 60);
  assert.equal(new Set(signs.map((s) => s.name)).size, signs.length);
  const ids = signs.flatMap((s) => s.of.map(([id]) => id));
  assert.equal(new Set(ids).size, ids.length);
  for (const s of signs) assert.ok(s.many >= s.of.length && s.of.length > 1 && s.of.every(([id, title]) => hasAtom(id) && !/[$\\*_]/.test(title)), s.name);
  for (const s of signs) {
    const tex = SIGNS.find(([, , , name]) => name === s.name)![2];
    for (const [id] of s.of) assert.ok(tex.some((t) => loadAtom(id)!.body.replace(/(\\mathbb)\s*\{?\s*/g, "$1 ").includes(t)), `${s.name}: ${id}`);
  }
});
