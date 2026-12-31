// Every reading as an assistant gets it: no mark is left in it, and each exercise that it names can be fetched.
import { strict as assert } from "node:assert";
import { test } from "node:test";
import "../../scripts/hooks.mjs";

const { developments } = await import("../../lib/developments.ts");
const { readdirSync } = await import("node:fs");
const { pageAsWritten } = await import("../../lib/pages.ts");
const { key, open } = await import("../../lib/mcp/tell.ts");

test("no reading holds a raw mark, and every exercise that one names has a key", () => {
  const raw: string[] = [];
  const refused: string[] = [];
  for (const id of developments().keys()) {
    const text = open(id)!;
    if (/^:::?[a-z]|^\+\+\+|\[\^|!\[[^\]]*\](?!\()/m.test(text)) raw.push(id);
    for (const [, named] of text.matchAll(/call answer_key with (\S+?)\.(?=\s|\))/g)) if (!key(named)) refused.push(named);
  }
  assert.deepEqual(raw, []);
  assert.deepEqual(refused, []);
});

test("so does no page that teaches an atom, and it comes with its atom", () => {
  const pages = readdirSync(new URL("../../../library/pages/", import.meta.url)).filter((f) => f.endsWith(".md") && f !== "README.md");
  assert.ok(pages.length > 100);
  const wrong: string[] = [];
  for (const id of pages.map((f) => f.slice(0, -3))) {
    const text = open(id)!;
    if (!text.includes("## Its page on the site") || /^:::?[a-z]|^\+\+\+|\[\^|!\[[^\]]*\](?!\()|\]\(\/|undefined/m.test(text)) wrong.push(id);
    for (const [, named] of text.matchAll(/call answer_key with (\S+?)\.(?=\s|\))/g)) if (!key(named)) wrong.push(named);
    const around = [pageAsWritten(id)!.front.reading ?? []].flat().map((r) => (typeof r === "string" ? r : r.id));
    wrong.push(...around.filter((r) => developments().has(r) && !text.includes(`(${r})`)));
  }
  assert.deepEqual(wrong, []);
  // The page asks more than the general question under the same name does.
  assert.match(key("grp.cosets.lagrange/from-memory")!, /mark the two places/);
});

test("the choices of a drill that asks for a fact may stand at the top of its file", () => {
  assert.match(key("practise/eight-and-fifteen")!, /Answer: \(e\)/);
});
