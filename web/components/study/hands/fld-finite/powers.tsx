"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { FIELDS, add, gap, name, size, solutions } from "./gf";
import "./finite.css";

const SIZES = [7, 8, 9, 25];
const letter = (q: number) => (q === 25 ? "r" : q === 9 ? "i" : "a");

/** The reader chooses a power m and sees which elements satisfy x^m = x, and whether they are closed under sums. */
export default function Powers() {
  const [i, setI] = useState(3);
  const [m, setM] = useState(4);
  const q = SIZES[i];
  const f = FIELDS[q];
  const good = solutions(f, m);
  const hole = gap(f, good);
  const say = (x: number) => name(f, x, letter(q));
  const cols = q === 8 ? 4 : f.n === 1 ? 7 : f.p;
  const rows = size(f) / cols;
  const [w, h] = [Math.min(84, 350 / cols), 46];
  return (
    <>
      <Choose names={SIZES.map((s) => `${s} elements`)} at={i} on={(k) => (setI(k), setM(Math.min(m, SIZES[k])))} label="How many elements the field has" />
      <p>
        Which elements satisfy x<sup><Scrub value={m} min={2} max={q} label="The exponent" on={setM} /></sup> = x ?
      </p>
      <div className="duo">
        <svg viewBox={`0 0 360 ${rows * h + 10}`} className="art" role="img" aria-label={`The solutions are ${good.map(say).join(", ")}`}>
          {Array.from({ length: q }, (_, x) => {
            const [cx, cy] = [180 + ((x % cols) - (cols - 1) / 2) * w, 5 + (rows - 1 - Math.floor(x / cols) + 0.5) * h];
            const on = good.includes(x);
            return (
              <g key={x}>
                <rect x={cx - w / 2 + 3} y={cy - h / 2 + 3} width={w - 6} height={h - 6} rx={9} className={on ? "fin__cell fin__cell--on" : "fin__cell"} />
                <text x={cx} y={cy + 5} className={on ? "fin__word fin__word--on" : "fin__word"}>
                  {say(x).replace(/ \+ /g, "+")}
                </text>
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">
            {good.length} solutions. {hole ? "They are no field." : good.length === q ? "They are the whole field." : "They form a field."}
          </p>
          <p>
            {hole
              ? `The sum of ${say(hole[0])} and ${say(hole[1])} is ${say(add(f, ...hole))}, and this is not a solution.`
              : good.length === q
                ? `Every element satisfies the equation.`
                : `All sums of two solutions are solutions again.`}
          </p>
          <p>{q === 8 ? "Here a³ = a + 1." : q === 9 ? "Here i² = −1 = 2." : q === 25 ? "Here r² = 2." : "Calculate modulo 7."}</p>
        </div>
      </div>
    </>
  );
}
