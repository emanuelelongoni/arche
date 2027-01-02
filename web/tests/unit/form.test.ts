// The marks are read as tools/form.py reads them: tests/test_form.py asks the same examples.
import { strict as assert } from "node:assert";
import { readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { formOf, withNotes, wordsOf } from "../../lib/form.ts";

type Example = { name: string; source: string; items: string[]; faults: [number, string][] };
const examples: Example[] = JSON.parse(readFileSync(path.join(import.meta.dirname, "../../../tests/fixtures/form/examples.json"), "utf8"));

for (const { name, source, items, faults } of examples)
  test(name, () => {
    const form = formOf(source);
    const told = form.items.map((i) => `${i.type} ${"name" in i ? i.name : "id" in i ? i.id : "atom" in i ? i.atom : ""}`.trim());
    assert.deepEqual(told, items);
    assert.deepEqual(form.faults.map((f) => [f.line, f.says]), faults);
  });

test("an exercise keeps its question, hints and answer apart", () => {
  const { items, notes } = formOf(":::write sum short | Two sums\nHow many?\n+++ hint\nCount twice.\n+++\nFour.\n:::");
  const [i] = items;
  assert.ok(i.type === "write");
  assert.deepEqual([i.size, i.title, i.text.trim(), i.hints.map((t) => t.trim()), i.answers.map((t) => t.trim())], ["short", "Two sums", "How many?", ["Count twice."], ["Four."]]);
  assert.equal(wordsOf(i, notes).trim(), "How many?");
});

test("a note follows the paragraph that it hangs on, also if it is written without a phrase", () => {
  const { items, notes } = formOf("A [short word][^a] and an end.[^b]\n\nNext.\n\n[^a]: First.\n\n[^b]: Second.");
  assert.ok(items[0].type === "prose");
  assert.equal(withNotes(items[0].text, notes, (note, phrase) => `(${phrase}: ${note})`).trim(), "A short word and an end.\n\n(short word: First.)\n\n(: Second.)\n\nNext.");
});
