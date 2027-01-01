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
  const [a, b, c, d] = p;
  const after = (which: number, s: number) => (which ? [a, b, c + s * a, d + s * b] : [a + s * c, b + s * d, c, d]);
  const fits = (q: number[]) => q.every((x) => Math.abs(x) <= 9);
  // the picture grows until the whole parallelogram is in it
  const xs = [a, c, a + c].map((x) => x * 22), ys = [b, d, b + d].map((y) => -y * 22);
  const [left, right] = [Math.min(-112, ...xs.map((x) => x - 14)), Math.max(134, ...xs.map((x) => x + 14))];
  const [top, bottom] = [Math.min(-150, ...ys.map((y) => y - 14)), Math.max(50, ...ys.map((y) => y + 14))];
  const at = (x: number, y: number) => `${x * 22} ${-y * 22}`;
  const done = p.join() === "1,0,0,1";
  return (
    <>
      <Choose names={STARTS.map((s) => `(${s[0]}, ${s[1]}) and (${s[2]}, ${s[3]})`)} at={i} on={start} label="The pair to begin with" />
      <div className="duo">
        <svg viewBox={`${left} ${top} ${right - left} ${bottom - top}`} className="lw" style={{ maxWidth: 380 }} role="img" aria-label={`The parallelogram of ${a}, ${b} and ${c}, ${d}`}>
          <path className="g" d={`M${left} 0H${right}M0 ${top}V${bottom}`} />
          <path className="shade" d={`M0 0L${at(1, 0)}L${at(1, 1)}L${at(0, 1)}Z`} />
          <path className="sheet" d={`M0 0L${at(a, b)}L${at(a + c, b + d)}L${at(c, d)}Z`} />
          <path className="l" d={`M0 0L${at(a, b)}`} />
          <path className="o" d={`M0 0L${at(c, d)}`} />
        </svg>
        <div className="duo__say" aria-live="polite">
          <p><i>v</i> = ({signed(a)}, {signed(b)}), <i>w</i> = ({signed(c)}, {signed(d)})</p>
          <p><i>v</i> ∧ <i>w</i> = {signed(minor([a, b], [c, d], [0, 1]))} · <i>e</i><sub>1</sub> ∧ <i>e</i><sub>2</sub></p>
          <div className="choose" role="group" aria-label="Slides">
            {MOVES.map(([name, which, s]) => <button key={name} type="button" disabled={!fits(after(which, s))} onClick={() => (put(after(which, s)), count(n + 1))}>{name}</button>)}
          </div>
          <p className="big">{done ? `There, after ${n} slides.` : "Lead it to the grey square."}</p>
          <p>The green side is <i>v</i>, the orange one is <i>w</i>. The first name in a button is the vector that changes. The coordinates stay between −9 and 9, and a button that would lead further is off. <button type="button" className="btn" onClick={() => start(i)}>Begin again</button></p>
        </div>
      </div>
    </>
  );
}
