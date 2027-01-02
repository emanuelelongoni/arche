import assert from "node:assert/strict";
import test from "node:test";
import { ALL, FOUR, LAMPS, PARTS, T, WAYS, alike, at, colour, nearestLight, needed, placed, read, shares, step, together, verdict, type Light } from "../../components/study/hands/geo-between/lights.ts";

const upTo = (n: number) => Array.from({ length: n + 1 }, (_, i) => i);

test("two halves: alike exactly with the amounts that the equation asks for", () => {
  for (const d of [[4, 3, 3], [1, 5, 4], [8, 1, 1], [5, 5, 0]] as Light[]) {
    const n = needed(d);
    // an integer search over all amounts and sides: signed amounts, left is negative
    for (const a of upTo(12)) for (const b of upTo(12)) for (const c of upTo(12)) for (const w of WAYS) {
      const v = [a, b, c].map((x, i) => (w.includes(i) ? -x : x));
      const parts = (left: boolean) => LAMPS.map((light, i) => ({ light, n: w.includes(i) === left ? Math.abs(v[i]) : 0 }));
      const [l, r] = [together([{ light: d, n: PARTS }, ...parts(true)]), together(parts(false))];
      // brightness does not count, so the halves are alike if the left is a multiple of the right
      const [s, t] = [shares(l), shares(r)];
      assert.equal(alike(l, r), !!t && s!.every((x, i) => Math.abs(x - t[i]) < 1e-9));
      if (alike(l, r) && l.of === r.of) assert.deepEqual(v.map((x) => x + 0), n);
      if (!w.length && n.some((x) => x < 0)) assert.ok(!alike(l, r));
    }
  }
});

test("the map: every light has its equation, and seven of the eight ways occur", () => {
  assert.equal(ALL.length, 66);
  const met = new Set<string>();
  for (const d of ALL) {
    const { n, left, right, off } = placed(d);
    assert.equal(n[0] + n[1] + n[2], PARTS);
    assert.ok(right.length > 0 && left.length + right.length + off.length === 3);
    for (const i of [0, 1, 2]) assert.equal(PARTS * d[i], n.reduce((s, x, k) => s + x * LAMPS[k][i], 0));
    const l = together([{ light: d, n: PARTS }, ...left.map((i) => ({ light: LAMPS[i], n: -n[i] }))]);
    assert.ok(alike(l, together(right.map((i) => ({ light: LAMPS[i], n: n[i] })))));
    if (!off.length) met.add(String(left));
    assert.deepEqual(nearestLight(...at(d)), d);
    for (const s of [1, -1]) for (const up of [true, false]) {
      const e = step(d, s, up);
      assert.ok(e.every((x) => x >= 0) && e[0] + e[1] + e[2] === 10);
    }
    assert.match(colour(d), /^rgb\(\d+ \d+ \d+\)$/);
  }
  assert.deepEqual([...met].sort(), WAYS.slice(0, 7).map(String).sort());
});

test("the meter: what it says about T is right for every choice of numbers", () => {
  const span = upTo(10).map((x) => x - 5);
  const kinds = new Set<string>();
  for (const a of span) for (const b of span) for (const c of span) {
    const m: Light = [a, b, c];
    const v = verdict(m);
    kinds.add(v.kind);
    assert.equal(v.kind === "blind", a === b && b === c);
    if (v.kind === "edge") assert.equal(v.same.length, 1);
    if (v.kind === "beyond") assert.ok(FOUR.every((l) => read(m, l.light) < v.t) || FOUR.every((l) => read(m, l.light) > v.t));
  }
  assert.equal(kinds.size, 4);
  for (const i of [0, 1, 2]) assert.equal(verdict([0, 1, 2].map((j) => (i === j ? 1 : 0)) as unknown as Light).kind, "between");
  assert.equal(verdict([-1, 0, 1]).kind, "edge");
  assert.equal(verdict([-3, 0, 2]).kind, "beyond");
  assert.equal(read([1, 1, 1], T), 10);
});
