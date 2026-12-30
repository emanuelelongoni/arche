import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import path from "node:path";
import test from "node:test";
import { parse } from "yaml";
import { answers, caseOf, draw, keyOf, numberOf, shown, writtenOf, type FamilyView } from "../../lib/drill.ts";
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

test("a reader may write a number that is not whole in several ways", () => {
  assert.deepEqual(["3/4", "0.75", ".75", "0,75", " 3 / 4 "].map(numberOf), [0.75, 0.75, 0.75, 0.75, 0.75]);
  assert.deepEqual(["1 1/2", "- 2 3/4", "40 000", "0,333", "1,5", "−7 / 2"].map(numberOf), [1.5, -2.75, 40000, 0.333, 1.5, -3.5]);
  assert.deepEqual(["−3", "-1/2", "–0.5", "12"].map(numberOf), [-3, -0.5, -0.5, 12]);
  for (const s of ["", "-", "1/", "/2", "1/0", "a", "1.2.3", "1e3", ".", "1,080", "40,000", "1 2", "12 3", "1 1/0"]) assert.ok(Number.isNaN(numberOf(s)), s);
  assert.deepEqual(keyOf(["1/2", "-3", 0.4]), [0.5, -3, 0.4]);
  const ok = answers;
  assert.ok(ok("0.333", "1/3") && ok("1/3", "1/3") && ok("0.667", "2/3") && ok("1.5915", "1.59") && ok("3/8", "0.375") && ok("5", "5"));
  assert.ok(ok("0.063", "1/16") && ok("0.001", "1/1024") && ok("−0.017", "-1/60") && ok("0.0333", "1/30"));
  assert.ok(!ok("0.3", "1/3") && !ok("0", "1/1024") && !ok("0.000", "0.00000001") && !ok("0.06", "0.0625") && !ok("0.062", "0.0637") && !ok("5.0001", "5") && !ok("1", "111/110") && !ok("0.39", "0.4") && !ok("5.001", "5") && !ok("one", "1"));
  // A fraction must be equal, unless the key is itself a long rounded decimal. A decimal number must be rounded rightly to the digits that it has.
  assert.ok(ok("111/110", "111/110") && ok("222/220", "111/110") && ok("1.009", "111/110") && ok("1.009090909", "111/110") && ok("2/2048", "1/1024") && ok("0.00098", "1/1024") && ok("0.0009765625", "1/1024") && ok("2/3", "0.6666667"));
  for (const x of ["101/100", "1009/1000", "1.004", "11100001/11000001", "1.009090910"]) assert.ok(!ok(x, "111/110"), x);
  for (const x of ["1/1030", "20000/20480001", "0.00097656245"]) assert.ok(!ok(x, "1/1024"), x);
  assert.ok(!ok("333/1000", "1/3") && !ok("63/503", "1/8") && !ok("0.1254", "1/8") && !ok("101/400", "1/4") && !ok("0.2549", "1/4"));
  assert.ok(ok("40 000/7", "40000/7") && ok("1 1/2", "3/2") && !ok("1/0", "1"));
  assert.deepEqual(writtenOf([1e-8, "1/8", 2]), ["0.00000001", "1/8", "2"]);
  assert.deepEqual([shown(1 / 3), shown(-0.5), shown(299 / 4096), shown(7)], ["1/3", "−0.5", "299/4096", "7"]);
});
test("every number in a key can be typed, and is then right", () => {
  for (const f of readdirSync(DIR).filter((x) => x.endsWith(".yaml") && x !== "background.yaml")) {
    const file = parse(readFileSync(path.join(DIR, f), "utf8")) as { piles?: { items: { id?: string; form?: string; answer?: unknown }[] }[] };
    for (const d of file.piles?.flatMap((p) => p.items) ?? []) if (d.form === "numbers") for (const key of writtenOf(d.answer)) {
      const k = numberOf(key);
      assert.ok(answers(shown(k), key), `${d.id}: ${key}`);
      if (Math.abs(k) >= 0.0005 || !k) assert.ok(answers(k.toFixed(3), key), `${d.id}: ${key} with three digits`);
    };
  }
});
