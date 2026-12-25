import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { parse } from "yaml";
import { exercise } from "../../lib/review/exercise.ts";
import { askFor, checked, passage, withFacts } from "../../lib/review/judge.ts";
import { markedUp, mendsMaths } from "../../lib/study/marked.ts";
import { compared, countOf, foundBy, type Known } from "../../lib/review/measure.ts";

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

test("the text before an exercise can be sent with it, without marks, pictures and other exercises", () => {
  const x = exercise("dev.ana.near.limits.distances-alone/additive")!;
  assert.match(x.before!, /halving distance/);
  assert.doesNotMatch(x.before!, /^:::|^::|^\+\+\+|\[\[|!\[|Guess in one line|What does the sequence know/m);
  assert.ok(!x.before!.includes(x.question.slice(0, 60)));
  assert.doesNotMatch(askFor(x, "a"), /<reading>/);
  assert.match(askFor({ ...x, answer: "" }, "a"), /<reading>/, "without an answer in the library it is sent");
  assert.match(askFor(x, "a", true), /<reading>[\s\S]+<\/reading>\n\nThe exercise:/);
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

test("ways of asking are compared run by run, and an arguable label is not counted", () => {
  const said = (outcome: "error" | "gap") => ({ used, outcome, remarks: [{ kind: outcome, quote: "x", text: "t" }] });
  const one = (id: string, run: number, outcome: "error" | "gap", either = false) => ({ id, exercise: "e", run, label: "error" as const, either, said: said(outcome), found: "placed" as const, seconds: 2 });
  const table = compared([{ name: "A", spent: 0.04, results: [one("a", 1, "error"), one("b", 1, "gap"), one("c", 1, "gap", true), { ...one("a", 2, "error"), found: "missed" as const }] }]);
  assert.match(table, /\| A \| 0, 1 \| 0, 0 \| 3 \| 0, 0 \| 0 \| 1\/2, 0\/0 \| 0, 0 \| 1 \| 1\.00 \| 2 \|/);
});

test("a slip is mended and has no weight, and one that rewrites the answer is dropped", () => {
  const source = "By defintion $xy = yz$, so they commute.";
  const slip = (quote: string, fix: string) => ({ kind: "slip" as const, quote, text: "Look here", fix });
  assert.deepEqual(checked(source, { judged: true, remarks: [slip("By defintion", "By definition")] }), { outcome: "none", remarks: [{ kind: "slip", quote: "By defintion", text: "", fix: "By definition" }] });
  for (const bad of [slip("not there", "x"), slip("By", ""), slip("By", "By"), slip("By", "x".repeat(60))]) assert.deepEqual(checked(source, { judged: true, remarks: [bad] }), { outcome: "none", remarks: [] });
});

const words = (html: string) => html.replace(/<span class="katex-html"[\s\S]*$/, "").replace(/<[^>]+>/g, "");
const shape = (m: ReturnType<typeof markedUp>) => m.blocks.map((b) => (b.type === "ink" ? ["ink"] : b.parts.map((p) => (p.type === "note" ? `#${p.of}` : p.type === "slip" ? `~${words(p.was)}>${words(p.now)}~` : p.mark ? `[${p.mark} ${words(p.html)}]` : words(p.html)))));

test("the marks stand in the answer where the passages are, and nothing of it is lost", () => {
  const source = "Let us see the the first case. It is clear.\n\nNow a secnd one follows, and al is done.";
  const m = markedUp(source, [
    { kind: "gap", quote: "It is clear.", text: "Why?" },
    { kind: "error", quote: "a secnd one follows", text: "No." },
    { kind: "gap", quote: "", text: "The third case?" },
    { kind: "slip", quote: "the the first", text: "", fix: "the first" },
    { kind: "slip", quote: "a secnd one", text: "", fix: "a second one" },
    { kind: "slip", quote: "and al is", text: "", fix: "and all is" },
  ]);
  assert.deepEqual(m.atEnd, [2]);
  assert.deepEqual(shape(m), [
    ["Let us see the ", "~the>~", " first case. ", "[gap It is clear.]", "#0"],
    ["Now ", "[error a ]", "~secnd>second~", "[error  one follows]", "#1", ", and ", "~al>all~", " is done."],
  ]);
  assert.deepEqual(shape(markedUp("so x is y", [{ kind: "slip", quote: "so x is y", text: "", fix: "so x is not y" }]))[0].filter((p) => p.startsWith("~")), ["~>not~"]);
});

test("a formula is marked whole, and slips in one formula are mended together", () => {
  const source = "Then $x^2 + y^2 + y^2 = n$ holds.";
  const m = markedUp(source, [{ kind: "error", quote: "y^2 = n", text: "No." }, { kind: "slip", quote: "x^2 + y^2 + y^2", text: "", fix: "x^2 + y^2 + z^2" }]);
  const slip = m.blocks[0].type === "words" ? m.blocks[0].parts.find((p) => p.type === "slip") : undefined;
  assert.ok(slip?.type === "slip" && slip.now.includes("x^2 + y^2 + z^2 = n") && slip.was.includes("x^2 + y^2 + y^2 = n"));
  const other = markedUp(source, [{ kind: "error", quote: "y^2 = n", text: "No." }]);
  assert.ok(other.blocks[0].type === "words" && other.blocks[0].parts.some((p) => p.type === "words" && p.mark === "error" && p.html.includes("x^2 + y^2 + y^2 = n")));
});

test("a slip mended in the mathematics is told from one in the language", () => {
  const slip = (quote: string, fix: string) => mendsMaths({ kind: "slip", quote, text: "", fix });
  assert.ok(slip("namely C_2 and C_2 × C_2", "namely C_4 and C_2 × C_2"));
  assert.ok(slip("$uf + vf = 1$", "$uf + vf' = 1$"));
  assert.ok(slip("it has 3 elements", "it has 6 elements"));
  assert.ok(!slip("a group of ordre $4$", "a group of order $4$"));
  assert.ok(!slip("must be be $1$", "must be $1$"));
});

test("a fact that the model found false is told as an error, unless it was told or mended already", () => {
  const source = "There are two groups of order 4, namely C_2 and C_2 × C_2.";
  const fact = { quote: "namely C_2", test: "It has two elements.", holds: false };
  const gap = { kind: "gap" as const, quote: "There are two groups of order 4, namely C_2 and C_2 × C_2", text: "Why?" };
  const error = { kind: "error" as const, quote: "namely C_2", text: "It has two elements." };
  assert.deepEqual(withFacts(source, [fact], [gap]), [error, gap]);
  const slip = { kind: "slip" as const, quote: "namely C_2 and", text: "", fix: "namely C_4 and" };
  assert.deepEqual(withFacts(source, [fact], [slip]), [slip]);
  const told = { kind: "error" as const, quote: "C_2 and C_2 × C_2", text: "Count." };
  assert.deepEqual(withFacts(source, [fact], [told]), [told]);
  assert.deepEqual(withFacts(source, [{ ...fact, holds: true }, { ...fact, quote: "not there" }], [gap]), [gap]);
});

test("a statement written from memory is reviewed against itself and its proof, each time anew", () => {
  const [first, third] = ["grp.sylow.containment/from-memory", "grp.sylow.containment/from-memory~3"].map((id) => exercise(id)!);
  assert.match(first.question, /^Without looking: what does “.+” say/);
  assert.match(first.answer, /\*\*Proof\.\*\*/);
  assert.deepEqual({ ...third, id: "" }, { ...first, id: "" });
  assert.equal(exercise("grp.sylow.containment/from-memory~"), null);
});
