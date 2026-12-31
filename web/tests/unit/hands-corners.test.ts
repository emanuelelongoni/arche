import { test as check } from "node:test";
import assert from "node:assert/strict";
import { closePairs, closeUnder, field, fromShadows, leads, missing, mod, monoid, odd, pairs, powers, quaternions, read, square, test, value, vote, type Law, type Pair } from "../../components/study/hands/alg-corners/laws.ts";

const law = (s: string, ring = false) => {
  const l = read(s, ring);
  assert.ok(typeof l !== "string", String(l));
  return l as Law;
};
const holds = (s: string, ring = false) => (ring ? [field(2), field(3), field(5)] : []).map((w) => !test(law(s, ring), w).bad);

check("laws of fields and of the six pairs", () => {
  assert.deepEqual(holds("x x' x = x", true), [true, true, true]);
  assert.deepEqual(holds("x x' = 1", true), [false, false, false]);
  assert.deepEqual(holds("x^6 = x^2", true), [true, true, true]);
  assert.deepEqual(holds("-x^2 + 2 x (y - 1) = 2x y - x x - 2x", true), [true, true, true]);
  for (const s of ["x x' x = x", "(x y)' = x' y'", "x (y + z) = x y + x z", "x^6 = x^2", "6 x = 0", "x^2 = x"]) {
    const l = law(s, true);
    assert.equal(!test(l, pairs(2, 3)).bad, !test(l, field(2)).bad && !test(l, field(3)).bad);
  }
});

check("what cannot be read is said in words", () => {
  for (const s of ["x", "x = = y", "x + y = y x", "(x = y", "x^ = e", "x = ", "a = b", "x = x)", "x^(2 = x", "x^( = x", "x^1001 = e", "x^-1001 = e", "x^2^3 = e"]) assert.equal(typeof read(s, false), "string", s);
  for (const s of ["1000 = 0", "x^1000 = 0", "x^(1000) = x", "x^2^3 = x^6", "x * = x"]) assert.equal(typeof read(s, true), "string", s);
  for (const s of ["x·-1 = -x", "x*-1 = -x", "x · y = y*x", "x·(-1) = -x", "(x^2)^3 = x^6", "x·-y z = -(x y z)"]) assert.deepEqual(holds(s, true), [true, true, true], s);
  assert.deepEqual(value(law("x^-3 = x").left, quaternions, { x: [1, 0] }), [1, 0]);
});

check("a power may stand before a closing bracket", () => {
  assert.ok(!test(law("(x y^2)^2 = (y^2 x)^2"), square).bad);
  assert.ok(!test(law("(x^2) y = y (x^2)"), quaternions).bad);
  assert.ok(!test(law("x^(-1) = x'"), square).bad);
  assert.ok(test(law("(x + y)^2 = (x^2) + (y^2)", true), field(3)).bad);
});

check("the two groups with eight elements", () => {
  for (const g of [square, quaternions]) for (const a of g.all) for (const b of g.all) for (const c of g.all) assert.ok(g.same(g.mul(g.mul(a, b), c), g.mul(a, g.mul(b, c))));
  assert.equal(test(law("x^2 = e"), square).good, 6);
  assert.equal(test(law("x^2 = e"), quaternions).good, 2);
  const words = ["x", "y", "x'", "x y", "y x", "x^2", "y^2", "e", "x^2 y^2", "(x y)^2", "x y x' y'", "x y x", "x^3 y", "x^4"];
  for (const a of words) for (const b of words) assert.equal(!test(law(`${a} = ${b}`), square).bad, !test(law(`${a} = ${b}`), quaternions).bad);
});

check("a set of rows is known from its shadows exactly if it is closed under the vote", () => {
  for (let s = 1; s < 256; s++) {
    const set = Array.from({ length: 8 }, (_, i) => i).filter((i) => (s >> i) & 1);
    assert.equal(!leads(set, vote), fromShadows(set).length === set.length);
    assert.deepEqual(closeUnder(set, vote), fromShadows(closeUnder(set, vote)));
  }
  assert.equal(leads([0, 3, 5, 6], odd), undefined);
  assert.deepEqual(fromShadows([0, 3, 5, 6]).length, 8);
});

check("differences fill every corner, the smaller and the larger do not", () => {
  const clock = (a: Pair, b: Pair, c: Pair): Pair[] => [[mod(a[0] - b[0] + c[0], 4), mod(a[1] - b[1] + c[1], 6)]];
  const all = closePairs([[0, 0], [1, 1]], clock);
  assert.equal(all.length, 12);
  assert.ok(all.every(([a, b]) => (a - b) % 2 === 0));
  assert.equal(missing(all), undefined);
  assert.deepEqual(missing([[0, 0], [0, 1], [1, 1]])?.fourth, [1, 0]);
});

check("machines", () => {
  assert.equal(monoid([[1, 0, 2], [0, 1, 2]]).length, 2);
  assert.deepEqual(powers([1, 0, 2]), { before: 0, cycle: 2 });
  assert.equal(monoid([[1, 1, 2], [0, 1, 2]]).length, 2);
  assert.ok(monoid([[1, 1, 1], [0, 2, 0]]).every((e) => powers(e.does).cycle === 1));
  assert.equal(monoid([[1, 2, 0], [1, 0, 2]]).length, 6);
});
