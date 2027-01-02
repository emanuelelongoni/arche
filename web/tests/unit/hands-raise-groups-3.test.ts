import assert from "node:assert/strict";
import test from "node:test";
import { blocked, clashes, copy, covered, different, grown, known, lay, named, open } from "../../components/study/hands/grp-cosets/berths.ts";
import { A4, D4, Q8, S3, all, clock, generated, inverse, isSubgroup, meet, same, size, sorted, type Group } from "../../components/study/hands/grp-cosets/groups.ts";

const RING = clock(12);
/** All sets that contain the identity. */
const withE = (g: Group) => Array.from({ length: 2 ** (size(g) - 1) }, (_, bits) => all(g).filter((x) => !x || (bits >> (x - 1)) & 1));

test("there is room at every free place exactly for subgroups, and mending leads to the generated subgroup", () => {
  for (const g of [clock(6), clock(8), RING, S3, D4, Q8, A4])
    for (const s of withE(g)) {
      const bad = all(g).filter((x) => !s.includes(x) && meet(copy(g, x, s), s).length);
      assert.deepEqual(clashes(g, s), bad);
      assert.equal(bad.length === 0, isSubgroup(g, s));
      assert.ok(s.every((x) => blocked(g, [0], s).includes(x)));
      assert.deepEqual(grown(g, s), generated(g, s));
    }
  assert.deepEqual(grown(RING, [0, 3]), [0, 3, 6, 9]);
});

test("a place is blocked exactly if a copy there would meet one that lies", () => {
  for (const g of [S3, D4, clock(7)])
    for (const s of withE(g))
      for (const laid of [[1], [2, 3]]) {
        const full = covered(g, laid, s);
        assert.deepEqual(blocked(g, laid, s), all(g).filter((x) => meet(copy(g, x, s), full).length));
        assert.deepEqual(sorted([...blocked(g, laid, s), ...open(g, laid, s)]), all(g));
      }
});

/** With how many copies laying can end, the first one at the identity. */
function ends(g: Group, s: number[]): number[] {
  const out = new Set<number>();
  const go = (laid: number[]) => {
    const fits = open(g, laid, s);
    if (!fits.length) out.add(laid.length);
    for (const x of fits) if (x > laid.at(-1)! || laid.length === 1) go([...laid, x]);
  };
  go([0]);
  return sorted(out);
}
test("laying ends between the two bounds, and the rectangle reaches both", () => {
  for (const g of [clock(8), S3])
    for (const s of withE(g))
      for (const n of ends(g, s)) assert.ok(n * blocked(g, [0], s).length >= size(g) && n * s.length <= size(g));
  assert.deepEqual(blocked(RING, [0], [0, 1, 6, 7]), [0, 1, 5, 6, 7, 11]);
  assert.deepEqual(ends(RING, [0, 1, 6, 7]), [2, 3]);
  assert.deepEqual(ends(RING, [0, 3, 6, 9]), [3]);
  assert.deepEqual(open(clock(6), [0], [0, 1, 3]), []);
});

test("the game: the square can always be laid, the rectangle clashes at 5", () => {
  assert.deepEqual(lay(RING, [0], [0, 1, 6, 7], 5), { shared: [0, 6] });
  assert.deepEqual(covered(RING, [0, 2, 4], [0, 1, 6, 7]), all(RING));
  for (const a of [1, 2, 4, 5, 7, 8, 10, 11]) {
    const then = lay(RING, [0], [0, 3, 6, 9], a);
    assert.ok("laid" in then);
    for (const b of all(RING)) if (!covered(RING, then.laid, [0, 3, 6, 9]).includes(b)) assert.ok("laid" in lay(RING, then.laid, [0, 3, 6, 9], b));
  }
});

test("a piece has at least |G| / |S| different copies, and only a subgroup has so few", () => {
  for (const g of [clock(7), RING, S3, D4, Q8, A4])
    for (const s of withE(g)) {
      assert.ok(different(g, s) * s.length >= size(g));
      assert.equal(different(g, s) * s.length === size(g), isSubgroup(g, s));
    }
  assert.deepEqual([[0, 4, 7], [0, 1, 6, 7], [0, 3, 6, 9], [0, 4, 8]].map((s) => different(RING, s)), [12, 6, 3, 4]);
  assert.equal(withE(RING).filter((s) => isSubgroup(RING, s)).length, 6);
});

test("84 of the 462 sets of six with e fill A₄ with two copies", () => {
  const six = withE(A4).filter((s) => s.length === 6);
  assert.equal(six.length, 462);
  const good = six.filter((s) => open(A4, [0], s).length);
  assert.equal(good.length, 84);
  // Each fits at an element of order two, and takes one of each pair x, gx.
  for (const s of good) for (const g of open(A4, [0], s)) assert.ok(A4.t[g][g] === 0 && all(A4).every((x) => s.includes(x) !== s.includes(A4.t[g][x])));
});

test("five or seven of twelve have twelve different copies, in each group at hand with twelve elements", () => {
  for (const g of [RING, A4]) for (const s of withE(g).filter((s) => s.length === 5 || s.length === 7)) assert.equal(new Set(all(g).map((a) => copy(g, a, s).join())).size, 12);
});

test("if S has fewer than one and a half times as many quotients, they are a subgroup", () => {
  for (const g of [RING, clock(11), S3, D4, Q8, A4])
    for (const s of withE(g)) {
      const d = blocked(g, [0], s);
      if (2 * d.length < 3 * s.length) assert.ok(isSubgroup(g, d));
      assert.ok(same(d, d.map((x) => inverse(g, x))));
    }
});

test("words", () => {
  assert.equal(named(RING, [2, 5, 8]), "2, 5 and 8");
  assert.equal(named(RING, [4]), "4");
  assert.equal(named(RING, [1, 2, 3, 4], 3), "1, 2 and 2 more");
  assert.ok(known([[0, 6]], [0, 6]) && !known([[0, 6]], [0]));
});
