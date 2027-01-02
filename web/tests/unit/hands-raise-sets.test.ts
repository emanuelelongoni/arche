import assert from "node:assert/strict";
import test from "node:test";
import { HOUSES, journey, sign, upTo, type Town } from "../../components/study/hands/set-numbers/counting.ts";
import { INSTRUCTIONS, remembered, told, walkers } from "../../components/study/hands/set-numbers/remembered.ts";

const lists = (n: number, m: number): number[][] => (n ? lists(n - 1, m).flatMap((f) => upTo(m).map((y) => [...f, y])) : [[]]);
const TOWNS: Town[] = [false, true].flatMap((road) => lists(4, road ? 7 : 6).map((o) => ({ next: [...o, 5, road ? 6 : 0], road })));

test("a town of one's own: the walk, and the first house at which two values are due", () => {
  for (const t of TOWNS) {
    const { way, back } = journey(t);
    const walk = upTo(40).reduce((o) => [...o, sign(t, o.at(-1)!)], [0]);
    assert.deepEqual(way, [...new Set(walk)].filter((x) => back >= 0 || x < HOUSES));
    if (back >= 0) upTo(40).forEach((k) => k >= back && assert.equal(walk[k], way[back + ((k - back) % (way.length - back))]));
    for (const it of INSTRUCTIONS) {
      const values = walk.reduce<number[]>((o, _, k) => [...o, k ? it.g(o[k - 1]) : it.first], []);
      const k = walk.findIndex((x, i) => values[walk.indexOf(x)] !== values[i]);
      const { clash } = told(t, it);
      if (k < 0) assert.equal(clash, null);
      else {
        const old = walk.indexOf(walk[k]);
        assert.deepEqual(clash, { house: walk[k], old: values[old], from: old ? walk[old - 1] : -1, now: values[k], sender: walk[k - 1] });
        assert.notEqual(clash!.from, clash!.sender);
      }
    }
  }
});

test("remembering once: the reached pairs (house, origin), each time one house more and the same circle", () => {
  for (const t of TOWNS) {
    // Towns whose houses are written as texts, so that remembering can be done by its definition, again and again.
    let first = "0";
    let next = (k: string) => String(sign(t, Number(k)));
    let name = (k: string) => [k];
    for (const times of upTo(4)) {
      const way = [first];
      while (way.length < 12 && !way.includes(next(way.at(-1)!))) way.push(next(way.at(-1)!));
      const { homes, back } = remembered(t, times, 12);
      if (journey(t).back < 0) assert.equal(back, -1);
      else {
        assert.equal(homes.length, journey(t).way.length + times);
        assert.equal(back, way.indexOf(next(way.at(-1)!)));
      }
      assert.deepEqual(homes.map(({ house, from }) => [house, ...from].join()), way.map((k) => name(k).join()));
      // (x, y) → (g(x), x), with the whole memory of x kept in y.
      const [f, g, n] = [first, next, name];
      first = `${f};nobody`;
      next = (k) => {
        const x = k.slice(0, k.lastIndexOf(";"));
        return `${g(x)};${n(x).join("/")}`;
      };
      name = (k) => {
        const i = k.lastIndexOf(";");
        const x = n(k.slice(0, i));
        const y = k.slice(i + 1).split("/");
        return y[0] === "nobody" ? [...x.slice(0, 1), "nobody"] : [x[0], ...y];
      };
    }
  }
});

test("two walkers meet twice, and the second time at the house with two origins", () => {
  for (const t of TOWNS) {
    const { way, back } = journey(t);
    const step = (x: number) => sign(t, x);
    let [slow, quick, k] = [0, 0, 0];
    do {
      [slow, quick, k] = [step(slow), step(step(quick)), k + 1];
      assert.deepEqual(walkers(t, k), { slow, quick, phase: slow === quick ? "met" : "apart" });
    } while (slow !== quick && k < 40);
    assert.equal(slow === quick, back >= 0);
    if (back < 0) continue;
    const moves = k;
    for (slow = 0, k++; slow !== quick; k++) {
      assert.deepEqual(walkers(t, k), { slow, quick, phase: "again" });
      [slow, quick] = [step(slow), step(quick)];
    }
    assert.deepEqual(walkers(t, k), { slow, quick, phase: "found" });
    assert.ok(k - moves - 1 <= moves);
    assert.equal(slow, way[back]);
    const origins = way.filter((x) => step(x) === slow).length + (slow === 0 ? 1 : 0);
    assert.equal(origins, 2);
  }
});
