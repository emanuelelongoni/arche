import "../../scripts/hooks.mjs";
import assert from "node:assert/strict";
import { test } from "node:test";

const { cameFrom, claimOf, turned, turnsOf } = await import("../../lib/false.ts");
const { hasAtom, loadAtom } = await import("../../lib/repo.ts");
const { statementIn } = await import("../../lib/lean.ts");

test("every theorem and every false claim in library/false-claims.yaml exists, and the claim is one", () => {
  for (const theorem of turned().keys()) {
    assert.ok(hasAtom(theorem), theorem);
    for (const { claim, converse, change } of turnsOf(theorem)) {
      assert.equal(loadAtom(claim)?.kind, "refuted-claim", claim);
      assert.ok(converse || change, `${claim} does not say what was changed`);
      assert.ok(cameFrom(claim).some((x: { theorem: string }) => x.theorem === theorem), claim);
      const said = claimOf(loadAtom(claim)!.body);
      assert.match(said, /^[^.\s][^]*[.?!$]$/, claim);
      assert.doesNotMatch(said, /^(False|The (following|claim) is false)\b/, claim);
    }
  }
});

test("a formal statement ends where its proof begins", () => {
  const file = "namespace Arche\n\n/-- A note. -/\ntheorem one (n : Nat) (h : n = 1) :\n    n + 0 = 1 := by\n  simp [h]\n\ntheorem oneMore : True := trivial\n";
  const found = statementIn(file, "Arche.one");
  assert.match(found!.statement, /^(\/-- A note\. -\/\n)?theorem one \(n : Nat\) \(h : n = 1\) :\n    n \+ 0 = 1$/);
  assert.equal(statementIn(file, "Arche.two"), null);
});
