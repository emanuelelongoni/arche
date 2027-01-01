import assert from "node:assert/strict";
import { test } from "node:test";
import { atMost } from "../../components/study/hands/at-most.ts";
import { VALUE, bound, coefficient, exact, grows, polynomial } from "../../components/study/hands/ana-deriv/arrive.ts";
import { SMOOTH, error, flat, guess, turns } from "../../components/study/hands/ana-deriv/wander.ts";

const near = (a: number, b: number, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`);

test("each derivative is the slope of the one before", () => {
  const h = 1e-5;
  for (const s of SMOOTH)
    for (let k = 0; k < 5; k++)
      for (let t = -3; t <= 3; t += 0.25) {
        const v = s.d(k + 1, t);
        near((s.d(k, t + h) - s.d(k, t - h)) / (2 * h), v, 1e-5 * (1 + Math.abs(v)));
      }
  for (let k = 0; k <= 5; k++) assert.equal(flat(k, 0), 0);
});

test("the slope of the error is one term, and the error ends at 0", () => {
  const h = 1e-5;
  const factorial = [1, 1, 2, 6, 24];
  for (const s of SMOOTH)
    for (let n = 0; n <= 4; n++)
      for (const x of [-3, -1.3, 0.7, 2.6]) {
        near(error(s, n, x, x), 0, 1e-12);
        for (const r of [0.1, 0.35, 0.6, 0.9]) {
          const t = r * x;
          const slope = (-s.d(n + 1, t) * (x - t) ** n) / factorial[n];
          near((error(s, n, t + h, x) - error(s, n, t - h, x)) / (2 * h), slope, 1e-4 * (1 + Math.abs(slope)));
        }
      }
});

test("the size of the error never grows if the next derivative keeps its sign, and turns only where it changes it", () => {
  let [kept, turned, still] = [0, 0, 0];
  for (const s of SMOOTH)
    for (let n = 0; n <= 4; n++)
      for (let j = -30; j <= 30; j++) {
        const x = j / 10;
        if (!j) continue;
        const at = turns(s, n, x);
        const e = Array.from({ length: 501 }, (_, i) => error(s, n, (i / 500) * x, x));
        const small = 1e-12 * (1 + Math.max(...e.map(Math.abs)));
        if (at === "never") {
          still++;
          e.forEach((v) => near(v, 0, 1e-12));
        } else if (!at.length) {
          kept++;
          e.forEach((v, i) => i && assert.ok(Math.abs(v) <= Math.abs(e[i - 1]) + small, `${s.name} ${n} ${x}`));
        } else {
          turned++;
          // Between two turns the error goes one way, and at a turn it goes back.
          const stops = [0, ...at, x];
          const ways = stops.slice(1).map((b, i) => Math.sign(error(s, n, b, x) - error(s, n, stops[i], x)));
          ways.forEach((w, i) => i && assert.equal(w, -ways[i - 1], `${s.name} ${n} ${x}`));
        }
      }
  assert.ok(kept > 50 && turned > 50 && still > 0);
  assert.equal((turns(SMOOTH[0], 2, 2.6) as number[]).length, 1);
  near((turns(SMOOTH[0], 2, 2.6) as number[])[0], Math.PI / 2, 1e-6);
  near((turns(SMOOTH[3], 1, 2) as number[])[0], Math.sqrt(2 / 3), 1e-6);
});

test("the polynomials of both files are the same at the centre 0", () => {
  for (const [a, b] of [[0, 0], [1, 1], [3, 3]])
    for (let n = 0; n <= 4; n++) for (const x of [-2, 0.5, 3]) near(polynomial(a, n, x), guess(SMOOTH[b], n, 0, x));
  near(coefficient(0, 5), 1 / 120);
});

test("the bounds hold for the sine and for e^x, and sink for good once the page says so", () => {
  for (const i of [0, 1] as const)
    for (let j = -40; j <= 40; j++) {
      const x = j / 10;
      for (let n = 0; n <= 30; n++) {
        assert.ok(Math.abs(VALUE[i](x) - polynomial(i, n, x)) <= bound(i, n, x) + 1e-12);
        if (!grows(i, n, x)) for (let m = n; m <= 40; m++) assert.ok(bound(i, m + 1, x) <= bound(i, m, x) * (1 + 1e-12));
      }
      assert.ok(!grows(i, 4, x) && bound(i, 40, x) < 1e-20);
    }
});

test("for 1/(1 + x²) the error has the size |x|^(2m+2)/(1 + x²): it sinks inside 1, stays ½ at 1 and grows outside", () => {
  for (let j = -40; j <= 40; j++) {
    const x = j / 10;
    for (let n = 0; n <= 12; n++) {
      const e = exact(2, n, x);
      near(VALUE[2](x) - polynomial(2, n, x), e, 1e-9 * (1 + Math.abs(e)));
      if (!j) continue;
      const next = Math.abs(exact(2, n + 2, x));
      near(next, x * x * Math.abs(e), 1e-9 * (1 + next));
      if (Math.abs(x) === 1) assert.equal(Math.abs(e), 0.5);
    }
  }
  for (const x of [-4, 0.1, 1, 3]) assert.equal(exact(3, 7, x), VALUE[3](x));
});

test("bounds are rounded up, never down", () => {
  assert.deepEqual([atMost(0.3536), atMost(0.25), atMost(1 / 3, 3), atMost(0.1 + 0.2, 1)], ["0.36", "0.25", "0.334", "0.3"]);
});
