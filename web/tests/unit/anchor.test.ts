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
  // A whole paragraph has nothing beside it.
  assert.equal(at("disjoint"), "54:disjoint");
});
