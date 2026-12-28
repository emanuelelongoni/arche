import assert from "node:assert/strict";
import test from "node:test";
import { error, height, outcome, seen, tooMuch, waits, weight, type Family, type Makers, type Wear } from "../../components/study/hands/ana-functions/errors.ts";

const near = (a: number, b: number, e = 1e-6) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`);

test("the scale: what is said about a weight in the long run holds in each year", () => {
  for (const m of ["story", "bound"] as Makers[])
    for (const w of ["slow", "like", "fast"] as Wear[])
      for (let c = 0; c <= 300; c += 10) {
        const end = outcome(m, w, c);
        for (let n = 1; n <= 600; n++) {
          const e = seen(m, w, c, n);
          near(e, tooMuch(m, n, weight(w, c, n)), 1e-8);
          assert.ok(e <= height(m, n));
          if (end.kind === "same") near(e, end.by, 1e-9);
          if (end.kind === "exact") assert.equal(e < 1e-9, n >= end.from);
        }
        if (end.kind === "fades") {
          assert.ok(seen(m, w, c, 1e6) < 0.2);
          assert.ok(seen(m, w, c, 1000) > 0);
        }
      }
});

test("waiting times: below one tenth from then on, and not one step before", () => {
  let most = 0;
  for (const f of ["kept", "tents", "powers", "blocks"] as Family[])
    for (let i = 0; i <= 100; i++) {
      const x = i / 100;
      const w = waits(f, x);
      if (f === "powers" && x === 1) {
        assert.equal(w, Infinity);
        continue;
      }
      if (w > 1) assert.ok(error(f, w - 1, x) >= 0.1 - 1e-9, `${f} ${x}`);
      for (let n = w; n < w + 300; n++) assert.ok(error(f, n, x) < 0.1 + 1e-9, `${f} ${x} ${n}`);
      if (f === "kept") {
        most = Math.max(most, w);
        for (let n = 1; n < 50; n++) assert.ok(error(f, n + 1, x) <= error(f, n, x));
      }
    }
  assert.equal(most, 4);
  for (const f of ["tents", "blocks"] as Family[]) assert.ok(waits(f, 0.001) > 900);
  assert.ok(waits("powers", 0.999) > 2000);
});
