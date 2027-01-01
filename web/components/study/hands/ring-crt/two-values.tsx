"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { minus, mod, poly, upTo } from "../ring-quotient/integers";
import "../ring-quotient/cells.css";

const GIVEN = [
  { a: 1, b: -1 },
  { a: 3, b: 0 },
  { a: 2, b: 1 },
  { a: 2, b: 2 },
];
const SPAN = 4;

/** Two values at two places that the reader chooses: which pairs does a polynomial with integer coefficients take? */
export default function TwoValues() {
  const [{ a, b, r, s }, set] = useState({ a: 1, b: -1, r: 1, s: 0 });
  const put = (c: Partial<{ a: number; b: number; r: number; s: number }>) => set({ a, b, r, s, ...c });
  const d = Math.abs(a - b);
  const fits = (p: number, q: number) => (d ? mod(p - q, d) === 0 : p === q);
  const ok = fits(r, s);
  const k = d ? (r - s) / (a - b) : 0;
  const f = poly([r - k * a, k], "x");
  const at = (v: number) => (v < 0 ? `(${minus(v)})` : `${v}`);
  return (
    <>
      <p>
        The value at <Scrub value={a} min={-5} max={5} label="The first place" on={(v) => put({ a: v })} /> shall be <Scrub value={r} min={-SPAN} max={SPAN} label="The first value" on={(v) => put({ r: v })} />, and the value at{" "}
        <Scrub value={b} min={-5} max={5} label="The second place" on={(v) => put({ b: v })} /> shall be <Scrub value={s} min={-SPAN} max={SPAN} label="The second value" on={(v) => put({ s: v })} />. Or press a pair of values.
      </p>
      <Choose names={GIVEN.map((g) => `at ${minus(g.a)} and ${minus(g.b)}`)} at={GIVEN.findIndex((g) => g.a === a && g.b === b)} on={(i) => put(GIVEN[i])} label="Two places to begin with" />
      <div className="duo">
        <div className="places" style={{ gridTemplateColumns: `2em repeat(${2 * SPAN + 1}, minmax(0, 1fr))`, gap: 3 } as React.CSSProperties}>
          <span className="places__name" />
          {upTo(2 * SPAN + 1).map((i) => (
            <span key={i} className="places__name">
              {minus(i - SPAN)}
            </span>
          ))}
          {upTo(2 * SPAN + 1).map((j) => [
            <span key={j} className="places__name">
              {minus(SPAN - j)}
            </span>,
            ...upTo(2 * SPAN + 1).map((i) => {
              const [p, q] = [i - SPAN, SPAN - j];
              return (
                <button key={i} type="button" style={{ minHeight: 30 }} aria-label={`Values ${minus(p)} and ${minus(q)}: ${fits(p, q) ? "reached" : "not reached"}`} data-on={fits(p, q) ? "full" : undefined} data-now={(p === r && q === s) || undefined} onClick={() => put({ r: p, s: q })} />
              );
            }),
          ])}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{ok ? `${f} does it.` : d ? "No polynomial with integer coefficients does it." : "One place has only one value."}</p>
          <p>
            {!d
              ? ok
                ? "Both conditions say the same."
                : `At ${minus(a)} it cannot be ${minus(r)} and also ${minus(s)}.`
              : ok
                ? `At ${minus(a)} it is ${minus(r)}, and at ${minus(b)} it is ${minus(s)}.`
                : `The difference of the two values is ${minus(r - s)}, and it would have to be a multiple of ${at(a)} − ${at(b)} = ${minus(a - b)}.`}
          </p>
          {(d === 1 || (d > 0 && !ok)) && <p>{d === 1 ? "The places are neighbours, so 1 lies in the sum of the two ideals, and every pair is reached." : `With fractions it would be ${line(a, b, r, s)}.`}</p>}
        </div>
      </div>
      <p className="lab" style={{ marginTop: 10 }}>
        Across: the value at {minus(a)}. Upwards: the value at {minus(b)}. Dark: reached
      </p>
    </>
  );
}

const ratio = (n: number, d: number) => {
  const g = ((x, y) => { while (y) [x, y] = [y, x % y]; return Math.abs(x); })(n, d) || 1;
  const [p, q] = [(n / g) * Math.sign(d), Math.abs(d / g)];
  return q === 1 ? `${Math.abs(p)}` : `${Math.abs(p)}/${q}`;
};
/** The straight line with the value r at a and s at b, with fractions. */
function line(a: number, b: number, r: number, s: number) {
  const [k, c] = [(r - s) * Math.sign(a - b), (a * s - b * r) * Math.sign(a - b)];
  const d = Math.abs(a - b);
  const one = k ? `${k < 0 ? "−" : ""}${ratio(k, d) === "1" ? "" : `${ratio(k, d)} `}x` : "";
  return !c && !k ? "0" : !k ? `${c < 0 ? "−" : ""}${ratio(c, d)}` : !c ? one : `${one} ${c < 0 ? "−" : "+"} ${ratio(c, d)}`;
}
