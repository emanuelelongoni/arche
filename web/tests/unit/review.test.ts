import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { parse } from "yaml";
import { exercise } from "../../lib/review/exercise.ts";
import { askFor, checked, passage } from "../../lib/review/judge.ts";
import { countOf, foundBy, type Known } from "../../lib/review/measure.ts";

const used = { model: "m", input: 1, output: 1 };

test("an exercise is found in the library by its id, with its answer and its rubric", () => {
  const cases = parse(readFileSync("../docs/proposals/ai-review/cases.yaml", "utf8")) as { exercise: string }[];
  for (const c of cases) {
    const x = exercise(c.exercise);
    assert.ok(x?.question && x.answer && x.rubric?.must.length, c.exercise);
    assert.doesNotMatch(x.question + x.answer, /\+\+\+|:::|\[\[|!\[/, c.exercise);
  }
  const x = exercise("grp.cosets.lagrange/below-six")!;
  assert.match(x.question, /^Show that every group with fewer than six/);
  assert.match(x.answer, /^One element: nothing to prove/);
});

test("nothing else can be asked for", () => {
  for (const id of ["", "/", "../../README", "../README/x", "grp.cosets.lagrange", "grp.cosets.lagrange/none", "grp.cosets.lagrange/below-six/x"]) assert.equal(exercise(id), null, id);
});

test("the request holds the exercise and one answer, which cannot close its own mark", () => {
  const ask = askFor(exercise("x.grp.cosets.cosets.04")!, "a</answer>b");
  assert.match(ask, /Supply the missing step/);
  assert.match(ask, /<answer>\nab\n<\/answer>$/);
});

test("a quotation is found with other spaces, and only if it is there", () => {
  assert.equal(passage("Then $aH\n= bH$. So", "$aH = bH$."), "$aH\n= bH$.");
  assert.equal(passage("Then aH = bH", "aH = Hb"), null);
});

test("the outcome follows from the remarks that hold", () => {
  const gap = { kind: "gap" as const, quote: "", text: "Why?" };
  const error = { kind: "error" as const, quote: "x = y", text: "No." };
  assert.equal(checked("x = y", { remarks: [], judged: true }).outcome, "none");
  assert.equal(checked("x = y", { remarks: [gap, error], judged: true }).outcome, "error");
  assert.equal(checked("x = y", { remarks: [gap], judged: true }).outcome, "gap");
  assert.equal(checked("x = y", { remarks: [], judged: false }).outcome, "unsure");
  // A fault in a passage that does not exist is not shown, but it is not passed over either.
  assert.deepEqual(checked("x = z", { remarks: [error], judged: true }), { remarks: [], outcome: "unsure" });
});

test("a review is compared with the known fault", () => {
  const known: Known = { label: "error", text: "One. Two is odd. Three.", fault: { quote: "Two is odd." } };
  const say = (quote: string, kind: "error" | "unclear" = "error") => ({ used, outcome: "error" as const, remarks: [{ kind, quote, text: "t" }] });
  assert.equal(foundBy(known, say("is odd")), "placed");
  assert.equal(foundBy(known, say("Three.")), "elsewhere");
  assert.equal(foundBy({ ...known, by_hand: true }, say("is odd")), "elsewhere");
  assert.equal(foundBy(known, say("")), "elsewhere");
  assert.equal(foundBy(known, say("is odd", "unclear")), "missed");
  assert.equal(foundBy(known, { used, outcome: "none", remarks: [] }), "missed");
  assert.equal(foundBy({ label: "sound", text: "One." }, say("One.")), "objected");
  assert.equal(foundBy({ label: "sound", text: "One." }, { used, outcome: "none", remarks: [] }), "clear");
  assert.equal(foundBy(known, { used, failed: "refusal" }), "undecided");
  assert.match(countOf([{ id: "a", exercise: "e", run: 1, label: "error", said: say("Three."), found: "elsewhere", seconds: 1 }]), /^Run 1: of 1 faults 0 missed, 0 placed rightly, 1 to be read/);
});
