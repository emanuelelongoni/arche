import "../../scripts/hooks.mjs";
import assert from "node:assert/strict";
import { readFileSync, readdirSync, existsSync } from "node:fs";
import { test } from "node:test";
import { parse as yaml } from "yaml";
import { blocks, parse } from "../../inquiry/parse.js";
// @ts-expect-error -- plain JavaScript without types
import { md } from "../../inquiry/kit.js";
import { exercise } from "../../lib/review/exercise.ts";

const { written } = await import("../../lib/written.ts");

const at = "../library/inquiries";
const names = readdirSync(at).filter((f) => existsSync(`${at}/${f}/text.md`));
const text = (name: string) => parse(readFileSync(`${at}/${name}/text.md`, "utf8"));

test("each inquiry in chapters is one of the plan, and its pieces are there", () => {
  assert.ok(names.length);
  for (const name of names) {
    const t = text(name);
    assert.equal(t.design, name);
    assert.match(t.colour, /^#[0-9a-f]{6}$/);
    const pieces = readFileSync(`${at}/${name}/pieces.js`, "utf8");
    // A piece stands in a shadow tree, and the document does not see into it.
    assert.doesNotMatch(pieces, /document\.(activeElement|querySelector|getElementById|body)/, name);
    for (const c of t.chapters) for (const b of blocks(c.body)) if (b.kind === "piece") assert.ok(pieces.includes(`\n  ${b.arg}(box)`), `${name}: ${b.arg}`);
  }
});

test("what a reader writes has a name of its own in each inquiry", () => {
  for (const name of names) {
    const all = text(name).chapters.flatMap((c) => blocks(c.body)).flatMap((b) => (b.kind === "try" ? [b.arg] : b.kind === "answer" ? [`answer${b.arg}`] : []));
    const file = `${at}/${name}.yaml`;
    if (existsSync(file)) all.push(...(yaml(readFileSync(file, "utf8")) as { id: string }[]).map((a) => a.id));
    assert.equal(new Set(all).size, all.length, name);
  }
});

test("a task and the question of an inquiry can be found for a review", () => {
  for (const name of names)
    for (const b of text(name).chapters.flatMap((c) => blocks(c.body))) {
      if (b.kind !== "try" && b.kind !== "answer") continue;
      const x = exercise(`inquiry.${name}/${b.kind === "try" ? b.arg : `answer${b.arg}`}`);
      assert.ok(x?.question && (x.answer || b.kind === "answer"), `${name}/${b.arg}`);
      assert.doesNotMatch(x.question + x.answer + x.before, /\+\+\+|:::/, `${name}/${b.arg}`);
    }
  for (const id of ["inquiry.none/a", "inquiry.homology/none", "inquiry.../a", "inquiry.homology/answer4"]) assert.equal(exercise(id), null, id);
});

test("a link leads to an entry, a reading or a source, also with a formula in its words", () => {
  for (const name of names) assert.doesNotMatch(JSON.stringify(written(name)), /\]\((?:[RQA]:|https?:|\/)/, name);
  assert.match(JSON.stringify(written("contraction")), /href=\\"\/atom\/top\.dynamics\.tent\\"/);
  assert.match(JSON.stringify(written("fixed-points")), /href=\\"https:\/\/en\.wikipedia\.org\/wiki\/PPAD_%28complexity%29\\"/);
  assert.match(md("[$a - |1 - 2t|$](A:top.dynamics.tent)"), /^<p><a href="\/atom\/top\.dynamics\.tent"><span class="m">/);
});

test("the reason of a link names a theorem by its title, not by its id", async () => {
  const { links } = await import("../../lib/inquiries.ts");
  const { hasAtom } = await import("../../lib/repo.ts");
  const { isUntitled } = await import("../../lib/render.ts");
  const bare = links().flatMap((l) => (l.reason.match(/(?<![\w./[|:`-])[a-z]+(?:\.[\w-]*\w)+/g) ?? []).filter((id) => hasAtom(id) && !isUntitled(id)));
  assert.deepEqual(bare, []);
});
