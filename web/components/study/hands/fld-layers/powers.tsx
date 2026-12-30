"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { afterPowers, repeated, type Term } from "./layers";
import { Poly } from "./poly";
import "./layers.css";

const FIELDS: { p: number; f: Term[] }[] = [
  { p: 2, f: [{ x: 6 }, { x: 0, t: 1 }] },
  { p: 2, f: [{ x: 4 }, { x: 2, s: 1 }, { x: 0, t: 1 }] },
  { p: 2, f: [{ x: 12 }, { x: 0, t: 1 }] },
  { p: 3, f: [{ x: 9 }, { x: 3, t: 1 }, { x: 0, t: 1 }] },
  { p: 3, f: [{ x: 9 }, { x: 0, t: 1 }] },
];
const [TOP, FOOT] = [22, 176];

/** The reader takes p-th powers of the generator until it lies in the visible layer. */
export default function Powers() {
  const [i, setI] = useState(0);
  const [k, setK] = useState(0);
  const { p, f } = FIELDS[i];
  const g = afterPowers(f, p, k);
  const n = f[0].x;
  const e = repeated(f, p);
  const now = repeated(g, p);
  // Heights go by the logarithm of the degree, so that equal steps look equal.
  const y = (d: number) => FOOT - ((FOOT - TOP) * Math.log(d)) / Math.log(n);
  const a = <><i>a</i>{k > 0 && <sup>{p ** k}</sup>}</>;
  return (
    <>
      <Choose names={FIELDS.map((c, j) => <span key={j}><Poly f={c.f} />, modulo {c.p}</span>)} at={i} on={(j) => (setI(j), setK(0))} label="The minimal polynomial of a" />
      <p>
        Take the {p === 2 ? "square" : "cube"} <Scrub value={k} min={0} max={3} label="How many times the power is taken" on={setK} /> {k === 1 ? "time" : "times"}, one after the other.
      </p>
      <div className="duo">
        <svg viewBox="0 0 230 200" className="art" role="img" aria-label={`The element has the degree ${g[0].x}. The visible layer has the degree ${n / e} of ${n}`}>
          {n > e && <rect x={70} y={y(n / e)} width={44} height={FOOT - y(n / e)} className="lay__seen" />}
          <rect x={70} y={TOP} width={44} height={y(n / e) - TOP} className="lay__hidden" />
          <path d={`M58 ${FOOT}H126M58 ${TOP}H126`} className="lay__axis" />
          <text x={50} y={FOOT + 5} className="lay__t" style={{ textAnchor: "end" }}>1</text>
          <text x={50} y={TOP + 5} className="lay__t" style={{ textAnchor: "end" }}>{n}</text>
          {n > e && <text x={50} y={y(n / e) + 5} className="lay__t" style={{ textAnchor: "end" }}>{n / e}</text>}
          <text x={136} y={(TOP + y(n / e)) / 2 + 5} className="lay__t" style={{ textAnchor: "start" }}>hidden</text>
          {n > e && <text x={136} y={(FOOT + y(n / e)) / 2 + 5} className="lay__t" style={{ textAnchor: "start" }}>visible</text>}
          <circle cx={92} cy={y(g[0].x).toFixed(1)} r={7} className="lay__root" />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">
            {a} has the degree {g[0].x}.
          </p>
          <p>
            Its minimal polynomial is <Poly f={g} minus={f.length === 2} />.
          </p>
          <p>
            {now > 1
              ? "All its roots are repeated. This element is not separable yet."
              : g[0].x === 1
                ? "It lies in the small field. Here nothing is visible, and everything is hidden."
                : k > Math.log(e) / Math.log(p) + 0.5
                  ? "It is separable and generates the same field as before. The element may change with more powers, but the field stays the same."
                  : "Its roots are simple. It generates exactly the visible layer."}
          </p>
        </div>
      </div>
    </>
  );
}
