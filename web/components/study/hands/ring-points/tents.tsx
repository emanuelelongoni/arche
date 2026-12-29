"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { upTo } from "../ring-quotient/integers";
import { bare, tent } from "./points";
import "./points.css";

const GIVEN: { name: string; c: number[]; w: number }[] = [
  { name: "a gap", c: [2, 6, 18], w: 5 },
  { name: "they only touch", c: [1, 9, 17], w: 4 },
  { name: "no common zero", c: [3, 10, 17], w: 5 },
  { name: "one is enough", c: [10, 10, 10], w: 12 },
];
const [U, X0, Y0] = [24, 40, 290];
const px = (t: number) => X0 + t * U;
const py = (v: number) => Y0 - v * 170;
const line = (f: (t: number) => number) => "M" + upTo(201).map((k) => `${px(k / 10).toFixed(2)} ${py(f(k / 10)).toFixed(2)}`).join("L");

/** Three tents that can be pulled along the interval: a common zero, or a sum of squares that has an inverse. */
export default function Tents() {
  const [{ c, w }, set] = useState({ c: GIVEN[0].c, w: GIVEN[0].w });
  const svg = useRef<SVGSVGElement>(null);
  const holes = bare(c, w);
  const put = (i: number, x: number) => set({ c: c.map((v, j) => (j === i ? clamp(Math.round(x), 0, 20) : v)), w });
  // Between two whole places the sum is convex, so its largest value stands at a whole place.
  const most = Math.max(...upTo(21).map((t) => c.reduce((s, x) => s + tent(x, w, t) ** 2, 0)));
  const wide = holes.some(([a, b]) => b > a);
  return (
    <>
      <p>
        Here are three other functions. Each is 1 at its top and falls to 0 at the distance {dec(w / 20)} on both sides, and it is 0 farther away. Pull the three tops. Or begin with
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.w === w && g.c.join() === c.join())} on={(i) => set(GIVEN[i])} label="Three functions to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 560 340" className="art art--square tents" role="group" aria-label="Three functions on the interval from 0 to 1, and the sum of their squares, divided by its largest value if this is more than 1. Orange marks show the common zeros.">
          <path d={`M${px(0)} ${Y0}H${px(20)}`} className="axis" />
          <text x={px(0)} y={Y0 + 28}>
            0
          </text>
          <text x={px(20)} y={Y0 + 28}>
            1
          </text>
          {c.map((x, i) => (
            <path key={i} d={line((t) => tent(x, w, t))} className="hop hop-b" />
          ))}
          <path d={line((t) => c.reduce((s, x) => s + tent(x, w, t) ** 2, 0) / Math.max(1, most))} className="tents__sum" />
          {holes.map(([a, b]) => (a === b ? <circle key={a} cx={px(a)} cy={Y0} r={7} className="tents__zero" /> : <path key={a} d={`M${px(a)} ${Y0}H${px(b)}`} className="tents__gap" />))}
          {c.map((x, i) => (
            <Grip key={i} svg={svg} x={px(x)} y={py(1)} now={x / 20} min={0} max={1} kind="a" label={`The top of function ${i + 1}`} move={(x) => put(i, (x - X0) / U)} nudge={(d) => put(i, x + d)} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{holes.length ? (wide ? "The three have common zeros." : `The three have ${holes.length > 1 ? "only a few common zeros" : "one common zero"}.`) : "The three have no common zero."}</p>
          <p>
            The green line is <i>h</i>, the sum of the three squares{most > 1 ? ", divided by its largest value so that it fits" : ""}. The orange marks are the common zeros.
          </p>
          {holes.length ? (
            <>
              <p>Multiply each of the three by some continuous real function and add. The result is zero at the orange places too, so it is never the function 1.</p>
              <p>All these combinations form an ideal inside the ideal of a point.</p>
            </>
          ) : (
            <>
              <p>
                The sum <i>h</i> is nowhere 0. So it has an inverse, and 1 is the sum of the three functions, each multiplied by a continuous one.
              </p>
              <p>The ideal that they generate is the whole ring.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
