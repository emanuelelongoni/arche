import assert from "node:assert/strict";
import { test } from "node:test";
import { arcOf, words } from "../../components/study/hands/grp-free/arcs.ts";
import { GROUPS, table } from "../../components/study/hands/grp-free/lost.ts";
import { PAPERS, comb, edges, generator, sums } from "../../components/study/hands/grp-free/paper.ts";
import { PLANS, generator as bracket, rings, spans, walk } from "../../components/study/hands/grp-free/plans.ts";
import { PUZZLES, clashes, link, take, turned } from "../../components/study/hands/grp-free/ring.ts";
import { common, plug, root } from "../../components/study/hands/grp-free/roots.ts";
import { ONE, RIDDLES, found, letter, times, value } from "../../components/study/hands/grp-free/shears.ts";
import { ball, inverse, reduce } from "../../components/study/hands/grp-free/words.ts";

test("a reduced word is the same in whichever order one strikes out", () => {
  const all = ball(3);
  assert.equal(all.length, 53);
  for (const u of all) for (const v of all) {
    assert.equal(reduce(u + v + inverse(v)), u);
    assert.equal(reduce(inverse(v) + inverse(u)), reduce(inverse(reduce(u + v))));
  }
});

test("every tree of a plan gives generators with which a walk home can be written", () => {
  for (const p of PLANS) {
    const n = p.arrows.length;
    const trees = Array.from({ length: 2 ** n }, (_, s) => p.arrows.map((_, k) => k).filter((k) => (s >> k) & 1)).filter((t) => spans(p, t));
    assert.ok(trees.length > 1);
    for (const t of trees) {
      for (let k = 0; k < n; k++) if (!t.includes(k)) assert.ok(rings(p, t, k));
      for (const w of ball(4)) {
        const { steps, at } = walk(p, w);
        if (at) continue;
        const g = steps.filter((s) => !t.includes(s.k)).map((s) => (s.forwards ? bracket(p, t, s.k).join("") : inverse(bracket(p, t, s.k).join(""))));
        assert.equal(reduce(g.join("")), w);
      }
    }
  }
});

test("pairs that come out of two words", () => {
  const sizes = (x: string, y: string) => GROUPS.map((g) => new Set(table(g.all, x, y)).size);
  assert.deepEqual(sizes("abbab", "bab"), [36, 64, 144]);
  assert.deepEqual(sizes("aa", "b"), [18, 16, 108]);
  assert.deepEqual(sizes("a", "babAB"), [30, 64, 120]);
  assert.deepEqual(sizes("a", "bbbbbbb"), [36, 64, 144]);
});

test("squared paper: one generator more than there are points", () => {
  for (const p of PAPERS.filter((q) => !q.endless)) {
    const out = edges(p).filter((e) => !comb(p, e)).map((e) => generator(p, e).join(""));
    assert.equal(new Set(out.map(reduce)).size, p.m * p.n + 1);
    for (const w of out) assert.deepEqual([sums(w)[0] % p.m, sums(w)[1] % p.n].map(Math.abs), [0, 0]);
  }
});

test("a relation between two words holds only on one line", () => {
  assert.deepEqual(common("abababab", "ababab"), { t: "ab", i: 4, j: 3 });
  assert.deepEqual(root("baaB"), { t: "baB", n: 2 });
  const all = ball(3);
  for (const u of all) for (const v of all) {
    const one = common(u, v);
    assert.equal(plug("abAB", u, v) === "", one !== null);
    if (one) assert.ok(plug("aaBB", u, v) !== "" || u === v);
  }
});

test("rings: conjugate words are found, whatever the conjugator", () => {
  assert.deepEqual(PUZZLES.map(([u, v]) => link(u, v)), ["ab", null, null, "Aba"]);
  for (const c of ball(3)) for (const g of ball(2)) {
    const u = reduce(g + c + inverse(g));
    const h = link(u, c)!;
    assert.equal(reduce(h + c + inverse(h)), u);
  }
  assert.equal(take("Babbab", clashes("Babbab")[0]), "abba");
  assert.equal(turned("aabb", 1), "abba");
});

test("matrices: the riddles can be undone, and with 1 there is a relation", () => {
  assert.deepEqual(value(RIDDLES[0], 2), [-19, 12, -8, 5]);
  for (const r of RIDDLES) assert.deepEqual([...inverse(r)].reverse().reduce((m, c) => times(letter(c, 2), m), value(r, 2)), [...ONE]);
  assert.equal(found(inverse(RIDDLES[1])), RIDDLES[1]);
  assert.deepEqual(value("aBaaBaaBaaBa", 1), [...ONE]);
  assert.equal(new Set(ball(6).map((w) => value(w, 2).join())).size, ball(6).length);
});

test("arcs: each word has its own, inside the arcs of its beginnings", () => {
  const near = (t: number, s: number) => t - Math.round((t - s) / Math.PI) * Math.PI;
  for (const n of [2, 3, 4]) for (const w of words(n)) {
    const [r, s] = arcOf(w.slice(0, -1));
    const [p, q] = arcOf(w).map((t) => near(t, (r + s) / 2));
    assert.ok(r < p && p < q && q < s, w);
  }
  for (const n of [1, 2, 3]) {
    const all = words(n).map(arcOf);
    for (const a of all) for (const b of all) if (a !== b) assert.ok(Math.abs(near((b[0] + b[1]) / 2, (a[0] + a[1]) / 2) - (a[0] + a[1]) / 2) > (a[1] - a[0] + b[1] - b[0]) / 2);
  }
});
