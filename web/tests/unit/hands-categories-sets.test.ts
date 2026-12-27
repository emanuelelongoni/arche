import assert from "node:assert/strict";
import test from "node:test";
import { F, decided, parts, type Point } from "../../components/study/hands/cat-cancel/fractions.ts";
import { broken, divisors, isomorphism, pairs, primes, spot } from "../../components/study/hands/cat-iso/orders.ts";
import { ASK16, ASK8, EIGHT, SIXTEEN, looks, type Group } from "../../components/study/hands/cat-maps/groups.ts";
import { reached, send, then as next, undo, type Frame } from "../../components/study/hands/cat-maps/moves.ts";
import * as N from "../../components/study/hands/set-numbers/counting.ts";
import { ALL, LAWFUL, after, then, trouble, undoes } from "../../components/study/hands/cat-products/tables.ts";
import { upTo } from "../../components/study/hands/set-maps/maps.ts";
import { PLANS, classes, clash, gcd, image, lastRight, preimage, said, value, walk, type Rule } from "../../components/study/hands/set-maps/sets.ts";

const lists = (n: number, m: number): number[][] => (n ? lists(n - 1, m).flatMap((f) => upTo(m).map((y) => [...f, y])) : [[]]);
const S3 = lists(3, 3).filter((f) => new Set(f).size === 3);

test("a rule for remainders: one look at 0 and 1 agrees with a long list of numbers", () => {
  for (const rule of ["x", "square", "power"] as Rule[])
    for (let m = 1; m <= 12; m++)
      for (let n = 1; n <= 12; n++) {
        const safe = upTo(150).every((x) => value(rule, x, n) === value(rule, x + m, n));
        const c = clash(rule, m, n);
        assert.equal(c === null, safe, `${rule} ${m} ${n}`);
        if (c) assert.ok((c[1] - c[0]) % m === 0 && value(rule, c[0], n) !== value(rule, c[1], n));
      }
  assert.equal(clash("power", 2, 3), null);
  assert.deepEqual(clash("power", 3, 3), [0, 3]);
});

test("the lamp: there is a walk exactly to the multiples of the greatest common divisor", () => {
  for (let a = 1; a <= 12; a++)
    for (let b = 1; b <= 12; b++)
      for (let t = 0; t <= 24; t++) {
        const w = walk(a, b, t, 24);
        assert.equal(w !== null, t % gcd(a, b) === 0, `${a} ${b} ${t}`);
        if (!w) continue;
        assert.deepEqual([w[0], w.at(-1)], [0, t]);
        for (let i = 1; i < w.length; i++) assert.ok([a, b].includes(Math.abs(w[i] - w[i - 1])));
      }
});

test("the enemy: the hat of the last one who is right changes nothing behind them, and in the end all are wrong", () => {
  for (const { says } of PLANS)
    for (const hats of lists(11, 2)) {
      let now = hats;
      for (let k = 0; k < 11 && lastRight(says, now) >= 0; k++) {
        const n = lastRight(says, now);
        const turned = now.map((h, i) => (i === n ? 1 - h : h));
        assert.deepEqual(said(says, turned).slice(n), said(says, now).slice(n));
        now = turned;
      }
      assert.equal(lastRight(says, now), -1);
    }
});

test("images, preimages and classes", () => {
  for (const f of lists(3, 4)) {
    assert.deepEqual(classes(f, 4).flat().sort(), [0, 1, 2]);
    for (const c of classes(f, 4)) assert.equal(new Set(c.map((x) => f[x])).size, 1);
    assert.deepEqual(image(f, preimage(f, [0, 1, 2, 3])), [...new Set(f)].sort());
  }
});

test("tables one after another do the work of both, and the brackets are tested on all triples", () => {
  assert.deepEqual(then([[3, 1], [2, 4]], [[2, 1], [1, 3]]), [[7, 6], [8, 14]]);
  let lawful = 0;
  for (const t of ALL) {
    const all = lists(3, 3).filter(([h, g, f]) => after(t, after(t, h, g), f) !== after(t, h, after(t, g, f)));
    assert.equal(trouble(t) === null, all.length === 0);
    lawful += +!all.length;
    for (const x of [1, 2]) if (undoes(t, x) >= 0) assert.equal(after(t, x, undoes(t, x)), 0);
  }
  assert.equal(new Set(ALL.map((t) => t.join())).size, 81);
  assert.equal(LAWFUL, lawful);
});

test("the values of F: what follows is the same for all F, and what does not follow differs for two of them", () => {
  const some = lists(2, 5).map(([i, j]): Point => [i - 2, j - 2]);
  const all = lists(2, 9).map(([p, q]) => ([i, j]: Point) => (p - 4) * i + (q - 4) * j);
  for (const a of some) for (const b of some) for (const p of some) {
    const zero = all.filter((G) => !G(a) && !G(b));
    assert.equal(decided([a, b], p), zero.every((G) => !G(p)));
  }
  assert.deepEqual([parts([2, -1]), F([-2, 1])], [[4, 3], 3]);
});

test("orders of divisors: the count of pairs tells apart what is not the same, for all numbers up to 60", () => {
  for (let m = 1; m <= 60; m++) {
    assert.equal(new Set(divisors(m).map((d) => spot(m, d).join())).size, divisors(m).length);
    assert.equal(primes(m).reduce((r, [p, e]) => r * p ** e, 1), m);
    for (let n = 1; n <= 60; n++) {
      if (divisors(m).length !== divisors(n).length) continue;
      const to = isomorphism(m, n);
      if (to) {
        assert.deepEqual([...to].sort((a, b) => a - b), divisors(n));
        assert.deepEqual([broken(divisors(m), to), broken(to, divisors(m))], [null, null]);
      } else assert.notEqual(pairs(m), pairs(n));
    }
  }
  assert.deepEqual([pairs(6), pairs(8)], [9, 10]);
});

test("cups and tiles", () => {
  for (const j of S3) for (const k of S3) {
    assert.deepEqual(next(next(k, undo(j)), j), k);
    assert.deepEqual(next(j, next(undo(j), k)), k);
    for (const i of [0, 1, 2]) for (const y of [0, 1, 2]) assert.ok(S3.some((p) => p.join() === send(j, i, y).join()) && send(j, i, y)[i] === y);
  }
  const [one, two] = [[1, 2, 3, 0], [2, 1, 3, 0]].map((f) => reached(f as Frame).map((g) => g.join()));
  assert.deepEqual([one.length, two.length, one.filter((g) => two.includes(g)).length, one.filter((g) => g.endsWith("0")).length], [12, 12, 0, 3]);
});

test("the hidden groups are groups, the questions tell them apart, and cyclic ones do not for sixteen elements", () => {
  const isGroup = (G: Group) => {
    const all = upTo(G.n);
    for (const a of all) {
      assert.deepEqual([G.times(a, 0), G.times(0, a)], [a, a]);
      assert.ok(all.some((b) => !G.times(a, b)));
      for (const b of all) for (const c of all) assert.equal(G.times(G.times(a, b), c), G.times(a, G.times(b, c)));
    }
  };
  [...EIGHT, ...SIXTEEN].forEach(isGroup);
  const row = (Gs: Group[], name: string) => Gs.map((G) => looks(G, [...ASK8, ...ASK16].find((q) => q.name === name)!));
  assert.deepEqual(row(EIGHT, "C₂"), [2, 4, 8, 6, 2]);
  assert.deepEqual(row(EIGHT, "C₄"), [4, 8, 8, 8, 8]);
  for (const q of ASK16.filter((x) => x.cyclic)) assert.equal(new Set(SIXTEEN.map((G) => looks(G, q))).size, 1);
  for (const [Gs, qs] of [[EIGHT, ASK8], [SIXTEEN, ASK16]] as const) assert.equal(new Set(Gs.map((G) => qs.map((q) => looks(G, q)).join())).size, Gs.length);
});

test("a town: the faults are those of the definitions, and an order is carried out if no door is asked for a second number", () => {
  for (const road of [false, true])
    for (const next of lists(4, road ? 7 : 6).map((o) => [...o, 5, road ? 6 : 0])) {
      const t = { next, road };
      const { way, back } = N.journey(t);
      const walk = upTo(40).reduce((o) => [...o, N.sign(t, o.at(-1)!)], [0]);
      assert.deepEqual(way, [...new Set(walk)].filter((x) => back >= 0 || x < N.HOUSES));
      if (back >= 0) upTo(40).forEach((k) => k >= back && assert.equal(walk[k], way[back + ((k - back) % (way.length - back))]));
      const { home, meet, left, lost } = N.faults(t);
      const all = upTo(road ? 50 : 6);
      assert.equal(home.length > 0, all.some((x) => N.sign(t, x) === 0));
      assert.equal(meet.length > 0, new Set(all.map((x) => N.sign(t, x))).size < all.length);
      assert.equal(left.length > 0 || lost, upTo(road ? 20 : 6).some((x) => !walk.includes(x)));
      // Six houses cannot satisfy the first two postulates.
      if (!road) assert.ok(home.length || meet.length);
      for (const { g } of N.ORDERS) {
        const values = walk.reduce<number[]>((o, _, k) => [...o, k ? g(o[k - 1]) : 1], []);
        const clean = walk.every((x, k) => values[walk.indexOf(x)] === values[k]);
        assert.equal(N.carried(t, g).quarrel === null, clean);
      }
    }
});

test("shuffles: a common one is found exactly if there is one, and then the two can be exchanged", () => {
  const S4 = lists(4, 4).filter((f) => new Set(f).size === 4);
  for (const a of S4)
    for (const b of S4) {
      const c = N.common(a, b);
      const is = S4.some((s) => [a, b].every((p) => upTo(4).some((i) => N.same(N.times(s, i), p))));
      assert.equal(c !== null, is);
      if (!c) continue;
      assert.deepEqual([N.times(c.c, c.i), N.times(c.c, c.j)], [a, b]);
      assert.deepEqual(N.then(a, b), N.then(b, a));
    }
});

test("stamps: from the first amount on everything can be paid, and the one before cannot", () => {
  for (let a = 1; a <= 12; a++)
    for (let b = 1; b <= 12; b++) {
      const paid = (n: number) => upTo(n + 1).some((i) => upTo(n + 1).some((j) => i * a + j * b === n));
      const from = N.fromHere(a, b);
      if (from < 0) assert.ok(N.gcd(a, b) > 1);
      else {
        assert.ok(from === 0 || !paid(from - 1));
        for (let n = from; n < from + 2 * a; n++) assert.ok(paid(n));
        // The picture has twelve rows, and the first cases are in it.
        assert.ok(from + a <= 12 * a);
      }
      for (let n = 0; n < 40; n++) assert.equal(N.payable(n, a, b), paid(n));
    }
});

test("rules for pairs: sum and product are rules for integers, place by place is none", () => {
  const pairs = upTo(81).map((i): N.Pair => [i % 9, Math.floor(i / 9)]);
  for (const x of pairs)
    for (const y of pairs) {
      assert.equal(N.value(N.RULES[0].make(x, y)), N.value(x) + N.value(y));
      assert.ok(N.value(N.RULES[1].make(x, y)) === N.value(x) * N.value(y));
      assert.equal(N.spoils(0, x, y) ?? N.spoils(1, x, y), null);
      assert.equal(N.spoils(2, x, y) === null, N.value(x) === 0 && N.value(y) === 0);
    }
});

test("lists that settle: from the place on all differences are small, and from the one before they are not", () => {
  const far = (list: number, from: number, e: number) => upTo(10).some((i) => upTo(10).some((j) => Math.abs(N.LISTS[list].at(from + i) - N.LISTS[list].at(from + j)) >= 1 / e - 1e-13));
  for (let e = 2; e <= 14; e++) {
    for (const list of [0, 1, 2]) {
      const place = N.settled(list, e);
      assert.ok(place >= 1 && place <= 30);
      assert.ok(!far(list, place, e), `${list} ${e}`);
      if (place > 1) assert.ok(far(list, place - 1, e), `${list} ${e}`);
    }
    for (const list of [3, 4]) assert.equal(N.settled(list, e), 0);
  }
  assert.deepEqual([1, 2, 3, 4, 5].map(N.LISTS[1].at), [1, 1.4, 1.41, 1.414, 1.4142]);
});

test("a + b√2: signs and roots agree with a search", () => {
  for (let a = -5; a <= 5; a++)
    for (let b = -5; b <= 5; b++) {
      assert.equal(N.side(a, b), Math.sign(a + b * Math.SQRT2));
      const r = N.rootOf(a, b);
      const is = upTo(121).some((i) => upTo(121).some((j) => ((c, d) => c * c + 2 * d * d === a && 2 * c * d === b)((i - 60) / 12, (j - 60) / 12)));
      assert.equal(r !== null, is, `${a} ${b}`);
      if (r) assert.deepEqual([r[0] ** 2 + 2 * r[1] ** 2, 2 * r[0] * r[1]], [a, b]);
      if (r && (a || b)) assert.ok(N.side(a, b) > 0 && N.side(a, -b) > 0);
    }
});
