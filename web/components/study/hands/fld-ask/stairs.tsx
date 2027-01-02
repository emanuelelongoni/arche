"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { heads, orbit, reduction, type Poly } from "./ask";
import "./ask.css";

const UP = ["", "", "²", "³", "⁴"];
const LOW = ["₁", "₂", "₃"];
const mono = (v: string, e: number[]) => e.map((n, i) => (n ? v + LOW[i] + UP[n] : "")).join("");
const signs = (list: { c: number; name: string }[]) => list.map(({ c, name }, i) => `${c < 0 ? (i ? " − " : "−") : i ? " + " : ""}${Math.abs(c) === 1 ? "" : Math.abs(c)}${name}`).join("") || "0";
const START = [[2, 0, 0], [3, 0, 0], [4, 0, 0], [2, 2, 0]];
const sums = (p: Poly) => signs(heads(p).map(({ e, c }) => ({ c, name: e[0] === e[2] ? mono("t", e) : `(${mono("t", e)} + …)` })));

/** The reader removes the leading term of a symmetric polynomial again and again. */
export default function Stairs() {
  const [i, setI] = useState(1);
  const [n, setN] = useState(0);
  const start = orbit(START[i]);
  const steps = reduction(start);
  const left = n ? steps[n - 1].left : start;
  const next = steps[n];
  const parts = steps.slice(0, n).map(({ c, s }) => ({ c, name: mono("s", s) }));
  return (
    <>
      <Choose names={START.map((e, k) => <i key={k}>{mono("t", e)} + …</i>)} at={i} on={(k) => (setI(k), setN(0))} label="The symmetric polynomial" />
      <div className="duo">
        <svg viewBox="0 0 170 128" className="art" role="img" aria-label={next ? `Columns of the heights ${next.a.join(", ")}` : "Nothing is left"} style={{ maxWidth: 230 }}>
          <path d="M20 112H150" style={{ stroke: "var(--sage)", strokeWidth: 1.4 }} />
          {next?.a.flatMap((h, c) => Array.from({ length: h }, (_, r) => <rect key={`${c} ${r}`} x={34 + 34 * c} y={88 - 24 * r} width={34} height={24} className="ask__stair" />))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p>Left: <i>{sums(left)}</i></p>
          <p>Subtracted: <i>{signs(parts)}</i></p>
          {next ? (
            <p>
              The leading term is <i>{signs([{ c: next.c, name: mono("t", next.a) }])}</i>. The rows of the stairs have the lengths {Array.from({ length: next.a[0] }, (_, r) => next.a.filter((h) => h > r).length).join(", ")}, so subtract <i>{signs([{ c: next.c, name: mono("s", next.s) }])}</i>.
            </p>
          ) : (
            <p className="big">Nothing is left after {n} steps.</p>
          )}
        </div>
      </div>
      <div className="choose">
        <button type="button" disabled={!next} onClick={() => setN(n + 1)}>Subtract it</button>
        <button type="button" disabled={!n} onClick={() => setN(0)}>From the beginning</button>
      </div>
    </>
  );
}
