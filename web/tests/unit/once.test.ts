import assert from "node:assert/strict";
import { test } from "node:test";
import { once } from "../../lib/once.ts";

const names: Record<string, string> = {
  "ring.domain": "Integral domain",
  "ring.many": "Polynomials in an arbitrary set of variables",
  "grp.lagrange": "Lagrange's theorem",
  "grp.order": "Order of an element",
  "grp.normal": "Normal subgroups",
};
const say = (s: string) => once(s, (id) => names[id] ?? null);

test("words that are the name of what follows become the link", () => {
  assert.equal(say("In every integral domain [[ring.domain]], it holds."), "In every [[ring.domain|integral domain]], it holds.");
  assert.equal(say("By Lagrange's theorem [[grp.lagrange]] it divides."), "By [[grp.lagrange|Lagrange's theorem]] it divides.");
  assert.equal(say("a normal subgroup [[grp.normal]]"), "a [[grp.normal|normal subgroup]]");
});

test("a name that only repeats a word goes into brackets, once", () => {
  assert.equal(say("the ring of polynomials [[ring.many]] is"), "the ring of polynomials ([[ring.many]]) is");
  assert.equal(say("(the ring of polynomials [[ring.many]])"), "(the ring of polynomials [[ring.many]])");
});

test("a sentence that waits for the name is left alone", () => {
  for (const s of ["the order of [[grp.order]]", "By [[grp.lagrange]] it divides.", "This is false [[grp.lagrange]].", "a domain [[ring.domain|of this kind]]", "with [[no.such]]", "$G$ [[grp.normal]]", "the missing step, inside [[grp.normal]]"]) assert.equal(say(s), s);
});
