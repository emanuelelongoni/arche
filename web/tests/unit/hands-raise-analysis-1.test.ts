import assert from "node:assert/strict";
import { test } from "node:test";
import { moments, speed, way } from "../../components/study/hands/ana-deriv/car.ts";
import { average, averages, DEEPEST, DRIVES, KINK, MINUTES, span, verdict, WHOLE } from "../../components/study/hands/ana-deriv/halves.ts";
import { most, lead, REACH, TS } from "../../components/study/hands/ana-deriv/lead-of.ts";
import { CURVES, ENOUGH, part } from "../../components/study/hands/ana-deriv/lines.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`);
const words = function* (n: number): Generator<number[]> {
  yield [];
  for (let len = 1; len <= n; len++) for (let k = 0; k < 2 ** len; k++) yield Array.from({ length: len }, (_, i) => (k >> (len - 1 - i)) & 1);
};

test("two halves make the whole, and the better half is never below 150", () => {
  for (const d of DRIVES) {
    near(average(d, 0, MINUTES), WHOLE);
    near(d.way(0), 0);
    near(d.way(MINUTES), 10);
    for (const path of words(8)) {
      const [u, v] = span(path);
      const m = (u + v) / 2;
      near((average(d, u, m) + average(d, m, v)) / 2, average(d, u, v), 1e-7);
      assert.ok(Math.max(average(d, u, m), average(d, m, v)) >= average(d, u, v) - 1e-7);
    }
  }
});

test("what the hunt says is true after every choice", () => {
  for (const i of [0, 1])
    for (const path of words(DEEPEST)) {
      const says = verdict(i, path);
      const all = averages(DRIVES[i], path);
      const [u, v] = span(path);
      const now = all.at(-1)!;
      const m = path.at(-1);
      if (says.startsWith("Slower")) {
        const other = average(DRIVES[i], ...span([...path.slice(0, -1), 1 - m!]));
        assert.ok(now < 150 && other > 150, `${path} ${now} ${other}`);
      } else if (says.startsWith("Still")) {
        assert.ok(now < 150 && all.slice(0, -1).some((a, n) => a >= 149.99999 && all[n + 1] < 150));
      } else if (says.startsWith("The needle jumps")) {
        // The kink cuts the span one to two or two to one, in turn.
        assert.ok(i === 1 && u < KINK && KINK < v);
        all.forEach((a, n) => near(a, n % 2 ? 135 : 150, 1e-6));
      } else if (says.startsWith("The needle does not")) {
        assert.ok(i === 1 && (v <= KINK || u >= KINK));
        near(now, DRIVES[1].needle((u + v) / 2)!, 1e-6);
      } else if (says.startsWith("The averages")) {
        near(now, DRIVES[0].needle((u + v) / 2)!, 4);
      } else if (path.length) assert.ok(now >= 150 - 1e-5, `${path}`);
    }
});

test("whoever always keeps a half that is not slower gets to a moment above 130", () => {
  for (const d of DRIVES) {
    const path: number[] = [];
    while (path.length < DEEPEST) path.push(average(d, ...span([...path, 1])) > average(d, ...span([...path, 0])) ? 1 : 0);
    const [u, v] = span(path);
    assert.ok(d.needle((u + v) / 2)! >= 150);
  }
});

test("the lead is greatest and least where the needle shows 150", () => {
  const pulls = Array.from({ length: 8 * REACH + 1 }, (_, i) => i / 4 - REACH);
  for (const a of pulls)
    for (const b of pulls)
      for (const c of pulls) {
        const w = [0, 2.5 + a, 5 + b, 7.5 + c, 10];
        const at = moments(w);
        if (at === "always") continue;
        assert.ok(at.length > 0);
        const all = TS.map((t) => lead(w, t));
        for (const t of TS) {
          assert.ok(Math.abs(lead(w, t)) < 1.5, `${w}`);
          const v = speed(w, t) * 60;
          assert.ok(v >= 0 && v < 400, `${w}: ${v}`);
        }
        for (const end of [Math.max(...all), Math.min(...all)])
          if (Math.abs(end) > 1e-9) assert.ok(at.some((t) => Math.abs(lead(w, t) - end) < 0.01), `${w}`);
        near(way(w, 4), 10);
        const says = most(w);
        assert.ok(!says.includes("0.00"), says);
        const fine = Array.from({ length: 4001 }, (_, i) => lead(w, i / 1000));
        if (says.includes("never ahead")) assert.ok(Math.max(...fine) < 1e-9, `${w}`);
        if (says.includes("never behind")) assert.ok(Math.min(...fine) > -1e-9, `${w}`);
      }
});

test("from the seventh magnification on the page may say what goes to 0", () => {
  const h = 1 / 2 ** ENOUGH;
  const [corner, bend] = CURVES;
  for (let c = -2; c <= 2; c += 0.25) {
    for (let k = 1; k < 13; k++) assert.ok(Math.max(part(corner, c, 2 ** -k), part(corner, c, -(2 ** -k))) >= 1);
    for (const f of CURVES.slice(1)) for (const s of [h, -h]) assert.ok(Math.abs(part(f, c, s) - Math.abs(c - f.slope!)) < 0.3);
  }
  assert.ok(part(bend, 0, 0.5) > 0.9 && part(bend, 0, 2 ** -12) < 0.01);
});
