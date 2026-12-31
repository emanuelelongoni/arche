"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { shadow, solutions, value, type Condition } from "./lights";
import "./shadow.css";

const GIVEN: { name: string; c: Condition; start: number }[] = [
  { name: "a x = 1", c: "inverse", start: 0.4 },
  { name: "x² = a", c: "square", start: 1 },
  { name: "a x² = 1", c: "inverse square", start: 0.4 },
  { name: "a x² + x + 1 = 0", c: "quadratic", start: 0.2 },
];
// Parameters from −2 to 2 and unknowns from −11 to 11.
const [AX, U, MID, V, FLOOR] = [320, 145, 150, 12.6, 316];
const X = (a: number) => AX + U * a;
const Y = (x: number) => MID - V * x;
const EDGE = 2.05;

/** A closed condition on (a, x), the light from above, and the shadow on the line of the parameters. */
export default function Shadow() {
  const [at, choose] = useState(0);
  const [bounded, bind] = useState(1);
  const [B, setB] = useState(5);
  const [a, setA] = useState(0.4);
  const svg = useRef<SVGSVGElement>(null);
  const { c, name } = GIVEN[at];
  const top = bounded ? B : Infinity;
  const strokes: { d: string; on: boolean }[] = [];
  const allowed = (x: number) => Math.abs(x) <= top + 1e-9;
  let last: { on: boolean; at: string } | null = null;
  for (let i = -1100; i <= 1100; i++) {
    const x = i / 100;
    const v = value(c, x);
    if (v === null || Math.abs(v) > 2.2) {
      last = null;
      continue;
    }
    const p = `${X(v).toFixed(1)} ${Y(x).toFixed(1)}`;
    const on = allowed(x);
    if (last && !last.on && on) {
      // The bound is reached here: the grey part ends and the allowed part begins at this point.
      strokes[strokes.length - 1].d += `L${p}`;
      strokes.push({ d: `M${p}`, on });
    } else if (!last || last.on !== on) strokes.push({ d: `M${last ? last.at : p}`, on });
    strokes[strokes.length - 1].d += `L${p}`;
    last = { on, at: p };
  }
  const found = solutions(c, a).filter(allowed);
  const seen = found.filter((x) => Math.abs(x) <= 11.4);
  const parts = shadow(c, top);
  const open = parts.some((p) => p.some(([v, belongs]) => Number.isFinite(v) && !belongs));
  const move = (v: number) => setA(clamp(Math.round(v * 100) / 100, -2, 2));
  const show = (x: number) => (Math.abs(x) >= 1000 ? dec(x, 0) : dec(x, 2));
  return (
    <>
      <p>
        Pull the parameter a. The unknown x may be {bounded ? <>a number from −<b>{B}</b> to <Scrub value={B} min={1} max={10} label="The bound for x" on={setB} /></> : "any number"}.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={at} on={(i) => (choose(i), setA(GIVEN[i].start))} label="The condition" />
      <div>
        <Choose names={["all numbers", "with a bound"]} at={bounded} on={bind} label="Which x are allowed" />
      </div>
      <svg ref={svg} viewBox="0 0 640 350" className="art shadow" role="group" aria-label={`The condition ${name} and its shadow`}>
        <path className="guide" d={`M20 ${MID}H620M${AX} 4V296`} />
        {bounded > 0 && <path className="bound" d={`M20 ${Y(B)}H620M20 ${Y(-B)}H620`} />}
        {strokes.map((s, i) => (
          <path key={i} className={s.on ? "curve curve--on" : "curve"} d={s.d} />
        ))}
        <path className="ray" d={`M${X(a)} 4V${FLOOR}`} />
        {seen.map((x) => (
          <circle key={x} className="hit" cx={X(a)} cy={Y(x)} r={5.5} />
        ))}
        <path className="guide" d={`M20 ${FLOOR}H620`} />
        {parts.map(([[p, inP], [q, inQ]], i) => {
          const [l, r] = [X(clamp(p, -EDGE, EDGE)), X(clamp(q, -EDGE, EDGE))];
          return (
            <g key={i}>
              {r > l && <path className="dark" d={`M${l} ${FLOOR}H${r}`} />}
              {Math.abs(p) < EDGE && <circle className={inP ? "end end--in" : "end"} cx={X(p)} cy={FLOOR} r={6} />}
              {Math.abs(q) < EDGE && <circle className={inQ ? "end end--in" : "end"} cx={X(q)} cy={FLOOR} r={6} />}
            </g>
          );
        })}
        <Grip svg={svg} x={X(a)} y={FLOOR} now={Math.round(a * 100)} min={-200} max={200} says={dec(a)} kind="b" label="The parameter a" move={(x) => move((x - AX) / U)} nudge={(d) => move(a + d * 0.02)} />
        <text x={AX - 14} y={16}>
          x
        </text>
        <text x={614} y={FLOOR - 14}>
          a
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p className="big">{found.length ? `a = ${dec(a)} is good: x ${found.every((x) => Math.abs(x * 100 - Math.round(x * 100)) < 1e-9) ? "=" : "≈"} ${found.map(show).join(" or ")}.` : `a = ${dec(a)} is not good.`}</p>
        <p>{open ? "The shadow is not closed. While a tends to 0, the solutions run away." : bounded ? "The shadow is closed. The solutions cannot leave the strip." : "Here the shadow is closed, although nothing keeps the solutions in a strip."}</p>
      </div>
    </>
  );
}
