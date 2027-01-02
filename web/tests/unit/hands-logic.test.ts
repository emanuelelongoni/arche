import assert from "node:assert/strict";
import test from "node:test";
import { DICTIONARIES, add, bits, carried } from "../../components/study/hands/log-objects/columns.ts";
import { and, not, opened, or, then, whole, type Open } from "../../components/study/hands/log-objects/open.ts";
import { euclid, least, next } from "../../components/study/hands/log-objects/primes.ts";
import { forks, leaves, run, turn, type Tree } from "../../components/study/hands/log-objects/trees.ts";
import { alike, symmetries } from "../../components/study/hands/log-sentences/alike.ts";
import { EQS, truth } from "../../components/study/hands/log-sentences/clocks.ts";
import { SAYS, TERMS, given, inserted } from "../../components/study/hands/log-sentences/insert.ts";
import { STEPS, correct, show, step, type Line } from "../../components/study/hands/log-sentences/lines.ts";
import { ask, back, ends, type May } from "../../components/study/hands/log-sentences/tables.ts";
import { answer, four, opening, type Watch } from "../../components/study/hands/log-sentences/watch-table.ts";
import { LAWS, fails } from "../../components/study/hands/alg-laws/tables.ts";

const range = (n: number) => Array.from({ length: n }, (_, i) => i);

test("nights: the four sentences, and the player who can win does", () => {
  for (const code of range(512)) {
    const w: Watch = range(3).map((x) => range(3).map((y) => !!((code >> (3 * x + y)) & 1)));
    const f = four(w);
    const [one, two] = [range(3).every((y) => range(3).some((x) => w[x][y])), range(3).some((x) => range(3).every((y) => w[x][y]))];
    assert.equal(f.night === undefined, one);
    assert.equal(f.always !== undefined, two);
    assert.equal(f.sleeper === undefined, range(3).every((x) => range(3).some((y) => w[x][y])));
    assert.equal(f.full !== undefined, range(3).some((y) => range(3).every((x) => w[x][y])));
    // The other player answers as well as possible: if the first one had no safe opening, the answer wins.
    if (opening(w, true) === undefined) for (const x of range(3)) assert.ok(!w[x][answer(w, true, x)]);
    if (opening(w, false) === undefined) for (const y of range(3)) assert.ok(w[answer(w, false, y)][y]);
  }
});

test("with the condition every line is correct, and without it every number becomes zero", () => {
  const all = (strict: boolean) => {
    const seen = new Map<string, Line>();
    let edge = [step(undefined, 0, strict) as Line];
    for (let d = 0; d < 7; d++) {
      edge.forEach((l) => seen.set(`${l.under} ${show(l.f)}`, l));
      edge = edge.flatMap((l) => STEPS.map((_, k) => step(l, k, strict)).filter((x): x is Line => typeof x !== "string"));
    }
    return seen;
  };
  const good = all(true);
  assert.ok(good.size > 8);
  assert.ok([...good.values()].every(correct));
  assert.ok(good.has("false ∀x (x = 0 → x = 0)"));
  assert.ok(!correct(all(false).get("false ∀x x = 0")!));
  assert.equal(typeof step(step(undefined, 0, true) as Line, 1, true), "string");
});

test("houses in a round: no other bijection respects what one sees", () => {
  const perms = (o: number[]): number[][] => (o.length ? o.flatMap((x, i) => perms([...o.slice(0, i), ...o.slice(i + 1)]).map((p) => [x, ...p])) : [[]]);
  for (const n of [3, 4, 5, 6]) for (const way of [true, false]) for (const code of range(2 ** n)) {
    const red = range(n).map((i) => !!((code >> i) & 1));
    if (n === 6 && code % 5) continue;
    const near = (x: number, y: number) => y === (x + 1) % n || (!way && x === (y + 1) % n);
    const real = perms(range(n)).filter((p) => p.every((v, i) => red[v] === red[i]) && range(n).every((x) => range(n).every((y) => near(x, y) === near(p[x], p[y]))));
    const hs = symmetries(n, red, way);
    assert.equal(hs.length, real.length);
    assert.deepEqual(alike(n, hs), range(n).map((x) => Math.min(...real.map((p) => p[x]))));
  }
});

test("clocks and inserted terms", () => {
  const e = (name: string) => EQS.findIndex((x) => x.name === name);
  assert.deepEqual([7, 5, 2].map((q) => truth(e("y · y = 1 + 1"), q, false)), [true, false, true]);
  assert.deepEqual(range(12).map((i) => i + 1).filter((q) => truth(e("y + y = 1"), q, false)), [1, 3, 5, 7, 9, 11]);
  assert.deepEqual(range(12).map((i) => i + 1).filter((q) => truth(e("y · y · y = y"), q, true)), [1, 2, 3, 6]);
  for (const s of SAYS.keys()) for (const t of TERMS.keys()) for (const y of range(6)) for (const z of range(6)) if (!TERMS[t].caught) assert.equal(given(s, t, y, z, 6), inserted(s, t, z, 6));
  assert.ok(TERMS.some((x, t) => x.caught && range(6).some((y) => given(0, t, y, 0, 6) !== inserted(0, t, 0, 6))));
});

test("cards to turn, and the tree of questions", () => {
  const turn = (m: May) => (["p1", "p0", "q1", "q0"] as const).filter((c) => new Set(back(m, c[0] as "p" | "q", +c[1] as 0 | 1)).size > 1).join();
  assert.equal(turn([[true, true], [false, true]]), "p1,q0");
  assert.equal(turn([[true, false], [true, true]]), "p0,q1");
  assert.equal(turn([[true, true], [true, false]]), "p1,q1");
  for (const code of range(256)) for (const order of [[0, 1, 2], [1, 0, 2], [2, 0, 1]]) {
    const t = range(8).map((l) => !!((code >> l) & 1));
    for (const l of range(8)) {
      const hit = ends(ask(t, order)).filter((e) => e.path.every(([i, v]) => !!(l & (4 >> i)) === v));
      assert.equal(hit.length, 1);
      assert.equal(hit[0].leaf, t[l]);
    }
  }
});

test("trees and primes", () => {
  let t: Tree = null;
  for (const at of ["", "0", "01", "1", "11", "110"]) t = turn(t, at);
  assert.equal(leaves(t), 7);
  assert.equal(forks(t), 6);
  assert.equal(run(t, 0, 2), 4);
  assert.equal(turn(turn(null, ""), ""), null);
  assert.deepEqual([1, 2, 3, 4, 5, 6].map((n) => least(euclid(n))), [2, 3, 7, 5, 11, 7]);
  assert.equal(BigInt(euclid(18)), range(18).reduce((a, i) => a * BigInt(i + 1), 1n) + 1n);
  assert.deepEqual([1, 2, 3, 7, 13, 18].map(next), [2, 3, 5, 11, 17, 19]);
});

test("open sets: “if” is the largest set that stays, and the laws of a Heyting algebra hold", () => {
  const all = range(128).map((c) => range(7).map((i) => !!((c >> i) & 1))).filter((s) => opened(s).join() === s.join()) as Open[];
  const below = (u: Open, v: Open) => u.every((o, i) => !o || v[i]);
  for (const u of all) for (const v of all) {
    for (const s of [or(u, v), and(u, v), then(u, v)]) assert.equal(opened(s).join(), s.join());
    for (const c of all) assert.equal(below(c, then(u, v)), below(and(c, u), v));
  }
  for (const u of all) assert.equal(whole(or(u, not(u))), u.every(Boolean) || !u.some(Boolean));
  assert.deepEqual(not(not([true, false, true, false, false, false, false])), [true, true, true, false, false, false, false]);
});

test("adding in columns, and carrying an operation along a dictionary", () => {
  for (const a of range(40)) for (const b of range(40)) assert.equal(add(bits(a), bits(b)).sum, bits(a + b));
  for (const code of range(3 ** 9)) {
    if (code % 7) continue;
    const m = range(3).map((x) => range(3).map((y) => Math.floor(code / 3 ** (3 * x + y)) % 3));
    for (const f of DICTIONARIES) LAWS.forEach((_, k) => assert.equal(!fails(m, k), !fails(carried(m, f), k)));
  }
});
