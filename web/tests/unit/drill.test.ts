import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import test from "node:test";
import { parse } from "yaml";
import { caseOf, draw, keyOf, type FamilyView } from "../../lib/drill.ts";
import { line, say } from "../../lib/say.ts";
import { permText, power, same, subgroups, symmetric, identity } from "../../lib/perms.ts";

const DIR = path.join(import.meta.dirname, "../../../library/drills");
const families = readdirSync(path.join(DIR, "families")).map((f): FamilyView => {
  const name = f.replace(".yaml", "");
  const y = parse(readFileSync(path.join(DIR, "families", f), "utf8"));
  return { ...y, name, options: Array.isArray(y.options) ? y.options : undefined, cases: JSON.parse(readFileSync(path.join(DIR, "banks", `${name}.json`), "utf8")) };
});

test("every case of every family fills its words, sets its mathematics and has a key within its options", () => {
  for (const f of families)
    for (const c of f.cases) {
      const d = caseOf(f, c, say, line);
      const words = [d.question, d.explanation, ...(d.options ?? []), ...(d.notes ?? []), ...(d.rows ?? []).map((r) => r.label)].join(" ");
      const seen = words.replace(/<annotation[\s\S]*?<\/annotation>/g, "").replace(/<[^>]*>/g, "");
      assert.ok(!words.includes("katex-error"), `${f.name} ${c.case}`);
      assert.ok(!/undefined|\$|@@|\{[A-Za-z]+\}/.test(seen), `${f.name} ${c.case}: ${seen}`);
      assert.ok(d.explanation.length > 20 && d.answer.length > 0, `${f.name} ${c.case}`);
      if (d.form === "choice") assert.ok(d.answer.every((i) => i >= 0 && i < d.options!.length), `${f.name} ${c.case}`);
      if (d.form === "numbers") assert.equal(d.answer.length, d.rows!.length, `${f.name} ${c.case}`);
    }
});

test("no case comes back before all have been met", () => {
  for (const f of families) {
    const met: string[] = [];
    for (let i = 0; i < Math.min(60, f.cases.length); i++) {
      const c = draw(f, met);
      assert.ok(!met.includes(c.case));
      met.push(c.case);
    }
    assert.ok(draw(f, f.cases.map((c) => c.case)));
  }
});

test("a key is a list of places: yes is the first, no the second", () => {
  assert.deepEqual([keyOf(true), keyOf(false), keyOf(3), keyOf([0, 2])], [[0], [1], [3], [0, 2]]);
});

test("the permutations that readers choose from", () => {
  assert.deepEqual([symmetric(0), symmetric(1)], [[[]], [[0]]]);
  assert.equal(symmetric(2).length, 2);
  const [S3, S4] = [symmetric(3), symmetric(4)];
  assert.deepEqual([S3.length, S4.length, subgroups(S3).length], [6, 24, 6]);
  assert.deepEqual(S3.map(permText).sort(), ["(1 2 3)", "(1 2)", "(1 3 2)", "(1 3)", "(2 3)", "e"]);
  assert.equal(S4.filter((g) => !same(power(g, 6), identity(4))).length, 6);
});
