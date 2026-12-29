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
        <svg viewBox="0 0 460 400" className="art art--square" role="img" aria-label="The orbit in the course of time. At the right edge are the places that it approaches.">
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
          <p className="big">{p === 0 ? "No end in sight." : p === 1 ? "It settles." : `It approaches ${p} places in turns.`}</p>
          <p>{p === 1 ? `The orbit converges to ${dec(at[0], 3)}.` : p > 1 && p <= 4 ? `They are ${[...at].sort((x, y) => x - y).map((v) => dec(v, 3)).join(", ")}, and the step moves them round.` : p > 4 ? "They form one cycle." : "After forty thousand steps nothing has repeated as far as the computer can tell. The marks at the edge show places that it still visits."}</p>
          <p>{a === 75 || a === 125 ? "It comes near very slowly here. For a slightly larger factor there are twice as many places." : p === 0 ? "Change the start a little. Do the places at the edge change?" : "Look for a factor with four places, and for one with three."}</p>
        </Said>
      </div>
    </>
  );
}
