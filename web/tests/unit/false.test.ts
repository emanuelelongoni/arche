import "../../scripts/hooks.mjs";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { parse } from "yaml";

const { cameFrom, claimText, turned, turnsOf } = await import("../../lib/false.ts");
const { hasAtom, loadAtom } = await import("../../lib/repo.ts");
const { statementIn } = await import("../../lib/lean.ts");

test("every theorem and every false claim in library/false-claims.yaml exists, and the claim is one", () => {
  for (const theorem of turned().keys()) {
    assert.ok(hasAtom(theorem), theorem);
    for (const { claim, converse, change } of turnsOf(theorem)) {
      assert.equal(loadAtom(claim)?.kind, "refuted-claim", claim);
      assert.ok(converse || change, `${claim} does not say what was changed`);
      assert.ok(cameFrom(claim).some((x: { theorem: string }) => x.theorem === theorem), claim);
      const said = claimText(claim);
      assert.match(said, /^[^.\s][^]*[.?!$]$/, claim);
      assert.doesNotMatch(said, /^(False|The (following|claim) is false|Is that|It is claimed)\b/, claim);
    }
  }
});

test("words written by hand belong to false claims that exist", () => {
  const { said } = parse(readFileSync(new URL("../../../library/false-claims.yaml", import.meta.url), "utf8"));
  for (const id of Object.keys(said)) {
    assert.equal(loadAtom(id)?.kind, "refuted-claim", id);
    assert.equal(claimText(id), said[id]);
  }
});

test("a formal statement ends where its proof begins, and says what its file assumes", () => {
  const file = `namespace Arche
variable (p : Nat)
section
variable (q : Nat)
end
variable {n : Nat}
  (hp : p = 2)
include hp

omit hp in
theorem free : True := trivial

theorem one.{u} (h : n = 1) :
    let m := n
    |m| = p - 1 ∧
      |p| = 2 := by
  simp [h]

theorem oneMore : True := trivial

theorem both : True ∧ True where
  left := trivial
  right := trivial

inductive Many
${"  | one\n".repeat(80)}
def two : Nat := 2
end Arche
`;
  const one = statementIn(file, "Arche.one")!;
  assert.equal(one.statement, "theorem one.{u} (h : n = 1) :\n    let m := n\n    |m| = p - 1 ∧\n      |p| = 2");
  assert.equal(one.given, "variable (p : Nat)\nvariable {n : Nat}\n  (hp : p = 2)\ninclude hp");
  assert.equal(one.line, 13);
  assert.ok(one.proved);
  assert.match(statementIn(file, "Arche.free")!.given, /omit hp in$/);
  assert.equal(statementIn(file, "Arche.both")!.statement, "theorem both : True ∧ True");
  assert.equal(statementIn(file, "Arche.Many")!.statement.split("\n").length, 81);
  assert.equal(statementIn(file, "Arche.two")!.proved, false);
  assert.equal(statementIn(file, "Arche.three"), null);
});
