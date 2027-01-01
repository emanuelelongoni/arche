"use client";

import { useState } from "react";
import { Choose, signed } from "../kit";
import { minor } from "./wedge";
import "./wedge.css";

const STARTS = [[2, 1, 1, 1], [3, 1, 2, 1], [3, 2, 1, 1], [5, 3, 3, 2]];
const MOVES = [["v + w", 0, 1], ["v − w", 0, -1], ["w + v", 1, 1], ["w − v", 1, -1]] as const;

/** Slides in the plane. The reader leads a pair to the unit square, and the product stays the same. */
export default function Slides() {
  const [i, choose] = useState(0);
  const [p, put] = useState(STARTS[0]);
  const [n, count] = useState(0);
  const start = (j: number) => (choose(j), put(STARTS[j]), count(0));
  const go = (which: number, s: number) => {
    const [a, b, c, d] = p;
    const q = which ? [a, b, c + s * a, d + s * b] : [a + s * c, b + s * d, c, d];
    if (q.every((x) => Math.abs(x) <= 9)) (put(q), count(n + 1));
  };
  const [a, b, c, d] = p;
  const at = (x: number, y: number) => `${x * 22} ${-y * 22}`;
  const done = p.join() === "1,0,0,1";
  return (
    <>
      <Choose names={STARTS.map((s) => `(${s[0]}, ${s[1]}) and (${s[2]}, ${s[3]})`)} at={i} on={start} label="The pair to begin with" />
      <div className="duo">
        <svg viewBox="-112 -150 246 200" className="lw" style={{ maxWidth: 380 }} role="img" aria-label={`The parallelogram of ${a}, ${b} and ${c}, ${d}`}>
          <path className="g" d="M-112 0H134M0 -150V50" />
          <path className="shade" d={`M0 0L${at(1, 0)}L${at(1, 1)}L${at(0, 1)}Z`} />
          <path className="sheet" d={`M0 0L${at(a, b)}L${at(a + c, b + d)}L${at(c, d)}Z`} />
          <path className="l" d={`M0 0L${at(a, b)}`} />
          <path className="o" d={`M0 0L${at(c, d)}`} />
        </svg>
        <div className="duo__say" aria-live="polite">
          <p><i>v</i> = ({signed(a)}, {signed(b)}), <i>w</i> = ({signed(c)}, {signed(d)})</p>
          <p><i>v</i> ∧ <i>w</i> = {signed(minor([a, b], [c, d], [0, 1]))} · <i>e</i><sub>1</sub> ∧ <i>e</i><sub>2</sub></p>
          <div className="choose" role="group" aria-label="Slides">
            {MOVES.map(([name, which, s]) => <button key={name} type="button" onClick={() => go(which, s)}>{name}</button>)}
          </div>
          <p className="big">{done ? `There, after ${n} slides.` : "Lead it to the grey square."}</p>
          <p>The green side is <i>v</i>, the orange one is <i>w</i>. The first name in a button is the vector that changes. <button type="button" className="btn" onClick={() => start(i)}>Begin again</button></p>
        </div>
      </div>
    </>
  );
}
