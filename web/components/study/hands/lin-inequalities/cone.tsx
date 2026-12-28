"use client";

import { useRef } from "react";
import { Frac, Grip, Scrub, kept, signed } from "../kit";
import { clamp } from "../numbers";
import { either, type P } from "./wall";
import "./inequalities.css";

const own = kept<{ a: P; c: P; b: P }>({ a: [3, 1], c: [1, 3], b: [-1, 2] });
const S = 32;
const X = (v: number) => 170 + v * S;
const Y = (v: number) => 170 - v * S;

/** Two generators and a vector b that the reader moves: its factors, or a wall. */
export default function Cone() {
  const { a, c, b } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const r = either(a, c, b);
  const far = (v: P, k: number) => `${X(v[0] * k)} ${Y(v[1] * k)}`;
  const l = (v: P) => 12 / (Math.hypot(...v) || 1);
  const line = a[0] * c[1] === a[1] * c[0];
  const num = (key: "a" | "c", i: 0 | 1, n: number) => <Scrub value={own.now()[key][i]} min={-4} max={4} px={18} label={`Column ${n}, coordinate ${i + 1}`} on={(v) => own.set({ [key]: own.now()[key].map((o, j) => (j === i ? v : o)) as P })} />;
  const dir = r.y && ([-r.y[1], r.y[0]] as P);
  const pair = (v: P) => `(${v.map(signed).join(", ")})`;
  const prod = (v: P) => signed(r.y![0] * v[0] + r.y![1] * v[1]);
  const move = (x: number, y: number) => own.set({ b: [clamp(Math.round(x), -5, 5), clamp(Math.round(y), -5, 5)] });
  return (
    <>
      <p>
        The columns are ({num("a", 0, 1)}, {num("a", 1, 1)}) and ({num("c", 0, 2)}, {num("c", 1, 2)}). Move the point <i>b</i>.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 340 340" className="art art--square halves" role="group" aria-label={r.y ? "The cone of the columns, and a line through 0 between it and b" : "The cone of the columns, with b in it"}>
          <svg x="5" y="5" width="330" height="330" viewBox="5 5 330 330">
            {!line && <path className="halves__one" d={`M170 170L${far(a, l(a))}L${X(a[0] * l(a) + c[0] * l(c))} ${Y(a[1] * l(a) + c[1] * l(c))}L${far(c, l(c))}Z`} />}
            <path className="axis" d="M5 170H335M170 5V335" />
            <path className="hop hop-a" d={`M170 170L${far(a, 1)}M170 170L${far(c, 1)}`} />
            <circle className="dot-a" cx={X(a[0])} cy={Y(a[1])} r={5} />
            <circle className="dot-a" cx={X(c[0])} cy={Y(c[1])} r={5} />
            {dir && <path className="halves__level" d={`M${far(dir, -l(dir))}L${far(dir, l(dir))}`} />}
          </svg>
          <Grip svg={svg} x={X(b[0])} y={Y(b[1])} now={b[0]} min={-5} max={5} says={`b is ${pair(b)}, ${r.y ? "outside" : "in the cone"}`} kind="b" label="The vector b" move={(x, y) => move((x - 170) / S, (170 - y) / S)} nudge={(d, up) => move(b[0] + (up ? 0 : d), b[1] + (up ? d : 0))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
          {r.f ? (
            <>
              <p className="big">
                {pair(b)} = <Frac {...r.f[0]} /> · {pair(a)} + <Frac {...r.f[1]} /> · {pair(c)}
              </p>
              <p>No factor is negative, so <i>b</i> lies in the cone.</p>
            </>
          ) : (
            <>
              <p className="big">
                <i>y</i> = {pair(r.y!)}
              </p>
              <p>
                <i>y</i> · {pair(a)} = {prod(a)} and <i>y</i> · {pair(c)} = {prod(c)}, but <i>y</i> · <i>b</i> = {prod(b)}. So <i>b</i> lies outside the cone. The broken line is the set of all <i>z</i> with <i>y</i> · <i>z</i> = 0.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
