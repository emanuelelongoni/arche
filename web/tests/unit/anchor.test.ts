import assert from "node:assert/strict";
import { test } from "node:test";
import { locate } from "../../lib/anchor.ts";

const TEXT = "Let $H$ be a subgroup. Two cosets of $H$ are equal or disjoint. So two cosets of $H$ have the same size.";
const at = (quote: string, before = "", after = "") => {
  const p = locate(TEXT, { quote, before, after });
  return p && TEXT.slice(0, p[0]).length + ":" + TEXT.slice(...p);
};

test("of equal passages the one with the same neighbours is found", () => {
  assert.equal(at("cosets of $H$", "be a subgroup. Two ", " are equal or"), "27:cosets of $H$");
  assert.equal(at("cosets of $H$", "or disjoint. So two ", " have the same"), "71:cosets of $H$");
});

test("a passage whose words were changed is found between its neighbours, and only there", () => {
  assert.equal(at("are the same or disjoint", "Two cosets of $H$ ", ". So two cosets"), "41:are equal or disjoint");
  assert.equal(at("a much longer passage that was taken out of the text altogether since then, and more", "Two cosets of $H$ ", ". So two cosets"), null);
  assert.equal(at("gone", "", ""), null);
  assert.equal(at("", "Let", "be"), null);
});

test("a few words are not taken for the same ones beside other words, and many are", () => {
  assert.equal(at("cosets of $H$", "The number of all left ", " divides the order"), null);
  assert.equal(at("$H$", "in the middle of ", " and nowhere"), null);
  // What was changed beside them on one side only does not matter.
  assert.equal(at("cosets of $H$", "or disjoint. So two ", " are as large"), "71:cosets of $H$");
  assert.equal(at("Two cosets of $H$ are equal or disjoint", "Everything new here. ", " And here."), "23:Two cosets of $H$ are equal or disjoint");
  // Of what was a whole paragraph or heading nothing else may stand in it.
  assert.equal(at("disjoint"), null);
  assert.deepEqual(locate(" Two cosets ", { quote: "Two cosets", before: "", after: " " }), [1, 11]);
  assert.equal(locate("Two cosets of $H$", { quote: "Two cosets", before: "", after: "" }), null);
});

test("a small change beside a few words does not lose them", () => {
  const was = "Every coset of $H$ is a set of the same size, and so a subgroup of a finite group always divides it.";
  const still = (quote: string, now: string) => {
    const i = was.indexOf(quote);
    const p = locate(now, { quote, before: was.slice(Math.max(0, i - 40), i), after: was.slice(i + quote.length, i + quote.length + 40) });
    return p && now.slice(...p);
  };
  assert.equal(still("Every coset", was.replace("of $H$ is", "for $H$ is")), "Every coset");
  assert.equal(still("divides it.", was.replace("always", "then")), "divides it.");
  assert.equal(still("subgroup", was.replace("so a subgroup of", "hence each subgroup in")), "subgroup");
  assert.equal(still("subgroup", "Here a subgroup is meant that has nothing to do with any of this at all."), null);
});
