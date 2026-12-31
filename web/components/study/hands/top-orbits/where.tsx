"use client";

import { useMemo, useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { endOf } from "./walk";

const SHOWN = 44;
const X = (n: number) => 34 + n * 8.6;
const Y = (v: number) => 200 - 150 * v;

/** The orbit of a number under 1 − ax², in time, and the places that it approaches. */
export default function Where() {
  const [a, setA] = useState(100);
  const [s, setS] = useState(50);
  const step = (v: number) => 1 - (a / 100) * v * v;
  const orbit = useMemo(() => {
    const o = [s / 100];
    while (o.length <= SHOWN) o.push(step(o[o.length - 1]));
    return o;
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [a, s]);
  const { p, at } = useMemo(() => endOf(a / 100, s / 100), [a, s]);
  return (
    <>
      <p>
        The step takes <i>x</i> to 1 − <Scrub value={a} min={20} max={200} px={4} label="The factor before the square, in hundredths" show={(v) => dec(v / 100)} on={setA} /> <i>x</i>². Start at <Scrub value={s} min={-100} max={100} px={4} label="The start, in hundredths" show={(v) => dec(v / 100)} on={setS} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 400" className="art art--square" role="img" aria-label={`The first ${SHOWN + 1} numbers of the orbit in the course of time. At the right edge ${a === 75 ? "is the fixed point 2/3, from the formula" : a === 125 ? "are the two places (1 ± √2)/2.5 of the cycle, from the formula" : p === 0 ? "are 300 numbers from the calculation after forty thousand steps, with rounding" : p === 1 ? "is the place that it seems to approach, by calculation with rounded numbers" : "are the places that it seems to approach, by calculation with rounded numbers"}.`}>
          <path className="axis" d={`M${X(0)} ${Y(0)}H420M${X(0)} ${Y(-1.1)}V${Y(1.1)}`} />
          {[-1, 0, 1].map((v) => (
            <text key={v} x={X(0) - 10} y={Y(v) + 5} textAnchor="end">
              {v < 0 ? "−1" : v}
            </text>
          ))}
          <path className="rl-thin" d={"M" + orbit.map((v, n) => `${round(X(n))} ${round(Y(v))}`).join("L")} />
          {orbit.map((v, n) => (
            <circle key={n} className="rl-dot--a" cx={round(X(n))} cy={round(Y(v))} r={3.6} />
          ))}
          {(p > 0 ? at : at.slice(0, 300)).map((v, i) => (
            <path key={i} className="rl-b" d={`M426 ${round(Y(v))}H450`} style={p === 0 ? { strokeWidth: 0.8 } : undefined} />
          ))}
        </svg>
        <Said tall="13em">
          <p className="big">{a === 75 ? "A fixed point is marked." : a === 125 ? "A cycle of two places is marked." : p === 0 ? "No cycle found." : p === 1 ? "It seems to settle." : `It seems to approach ${p} places in turns.`}</p>
          <p>{a === 75 ? "The mark at the edge comes directly from the fixed point 2/3, not from a calculation of the orbit." : a === 125 ? "The marks at the edge come directly from the cycle of the two numbers (1 ± √2)/2.5, not from a calculation of the orbit." : p === 1 ? `The calculation suggests a limit near ${dec(at[0], 3)}.` : p > 1 && p <= 4 ? `The calculation suggests a cycle near ${[...at].sort((x, y) => x - y).map((v) => dec(v, 3)).join(", ")}.` : p > 4 ? `The calculation suggests a cycle of ${p} places.` : "After forty thousand steps the computer looked for a cycle of at most 32 places and found none. The marks at the edge show 300 later numbers of its calculation. The rounding can have led it far away from the true orbit."}</p>
          <p>{a === 75 || a === 125 ? "At this factor the search for a cycle is left out. Make the factor larger by 0.01 and compare." : p === 0 ? "Change the start a little. Do the places at the edge change?" : "Look for a factor with four places, and for one with three."}</p>
        </Said>
      </div>
    </>
  );
}
