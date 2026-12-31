"use client";

import { useRef, useState } from "react";
import { Choose, Grip, place, signed } from "../kit";
import { digits, pair } from "./draw";
import "./draw.css";

const STARTS: [number, number][] = [
  [5, 6],
  [1, -1],
  [2, 1],
  [2, 3],
];
const [W, H, u, ox, oy] = [360, 330, 28, 112, 214];
const at = (x: number, y: number) => [ox + u * x, oy - u * y];
const clamp = (v: number, a: number, b: number) => Math.min(b, Math.max(a, v));
const eq = (s: number, q: number) => `x²${s ? ` ${s > 0 ? "−" : "+"} ${Math.abs(s) === 1 ? "" : Math.abs(s)}x` : ""}${q ? ` ${q > 0 ? "+" : "−"} ${Math.abs(q)}` : ""} = 0`;

/** One circle solves a quadratic equation: the reader moves the end of the diameter. */
export default function Circle() {
  const [[s, q], set] = useState<[number, number]>([5, 6]);
  const svg = useRef<SVGSVGElement>(null);
  const go = (x: number, y: number) => set([clamp(Math.round(x), -2, 6), clamp(Math.round(y), -2, 6)]);
  const [cx, cy] = at(s / 2, (1 + q) / 2);
  const r = (u * Math.hypot(s, q - 1)) / 2;
  const roots = pair(s, q);
  const [ax, ay] = at(0, 1);
  const [bx, by] = at(s, q);
  const near = (x: number) => (Number.isInteger(x) ? signed(x) : digits(x));
  return (
    <>
      <Choose names={STARTS.map(([s, q]) => eq(s, q))} at={STARTS.findIndex(([a, b]) => a === s && b === q)} on={(i) => set(STARTS[i])} label="An equation" />
      <p>Drag the end of the diameter. The other end stays at (0, 1).</p>
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art" role="group" aria-label="A circle and the horizontal axis">
          <path d={`M0 ${oy}H${W}M${ox} 0V${H}`} className="axis" />
          {[-2, -1, 1, 2, 3, 4, 5, 6].map((k) => (
            <path key={k} d={`M${ox + u * k} ${oy - 4}v8`} className="axis" />
          ))}
          <circle cx={cx} cy={cy} r={r} className="drw__circle" />
          <path d={`M${ax} ${ay}L${bx} ${by}`} className="drw__thin" />
          <circle cx={ax} cy={ay} r={5} className="drw__dot" />
          {roots.map((x) => (
            <circle key={x} cx={ox + u * x} cy={oy} r={6.5} className="drw__root" />
          ))}
          <Grip svg={svg} x={bx} y={by} now={s} says={`at ${s}, ${q}`} kind="a" label="The end of the diameter" move={(x, y) => go((x - ox) / u, (oy - y) / u)} nudge={(d, up) => (up ? go(s, q + d) : go(s + d, q))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">{eq(s, q)}</p>
          <p>
            {roots.length === 2 ? `The circle meets the axis at ${near(roots[0])} and ${near(roots[1])}.` : roots.length === 1 ? `The circle touches the axis at ${near(roots[0])}.` : s === 0 && q === 1 ? "The two ends are the same point, and the circle is only this point. It misses the axis." : "The circle misses the axis. There is no real solution."}
          </p>
          <p>
            The end of the diameter is ({signed(s)}, {signed(q)})
            {roots.length === 2 ? ": the sum and the product of the two solutions." : roots.length === 1 ? ": twice the solution, and its square." : "."}
          </p>
        </div>
      </div>
    </>
  );
}
