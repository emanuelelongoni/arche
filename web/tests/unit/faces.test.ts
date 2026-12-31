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
const { TOPS, under } = await import("../../lib/faces/make/descent.ts");
const { hasAtom, hasReading } = await import("../../lib/repo.ts");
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
  assert.equal(film.rows.filter((r) => typeof r === "string" || (r as [number])[0] === 2).length, all.length);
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
