"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { told } from "./means";
import { centre, state } from "./weights";
import "./inequalities.css";

const BELIEF = [0.5, 0.3, 0.2];
const SECOND = [1, 2, 2];
const NAMES = ["a product", "a forecast", "two lists"];
const [L, R, LOW, TOP] = [34, 440, 310, 24];
/** For each mask the part of the plane that is drawn: from, to, lowest, highest. */
const WINDOWS = [
  [0, 9, -1.2, 2.6],
  [0, 5.2, -3.4, 1.8],
  [-2.4, 3.4, -1, 11.6],
];
const list = (v: number[], n = 2) => `(${v.map((x) => dec(x, n)).join(", ")})`;
const sum = (v: number[]) => v.reduce((s, x) => s + x, 0);

/** Three inequalities as beads on a curve: the reader pulls the beads, and the words say what this means under each mask. */
export default function Masks() {
  const [mask, setMask] = useState(0);
  const [x, setX] = useState([1, 3, 5, 7]);
  const [q, setQ] = useState([0.7, 0.15, 0.15]);
  const [r, setR] = useState([-1, 1.5, 2.5]);
  const svg = useRef<SVGSVGElement>(null);
  const beads = [x, q.map((v, i) => v / BELIEF[i]), r][mask];
  const weights = [x.map(() => 1 / x.length), BELIEF, SECOND.map((b) => (b * b) / 9)][mask];
  const f = mask === 2 ? (v: number) => v * v : Math.log;
  const [from, to, low, high] = WINDOWS[mask];
  const X = (v: number) => L + ((v - from) / (to - from)) * (R - L);
  const Y = (v: number) => LOW - ((v - low) / (high - low)) * (LOW - TOP);
  const c = centre(beads, weights, f);
  const put = (i: number, v: number) => {
    if (mask === 0) setX(x.map((w, k) => (k === i ? clamp(Math.round(v * 2) / 2, 0.5, 8.5) : w)));
    else if (mask === 1) setQ(state(q, i, v * BELIEF[i]));
    else setR(r.map((w, k) => (k === i ? clamp(Math.round(v * 2) / 2, -2, 3) : w)));
  };
  const start = mask === 2 ? from : Math.exp(low);
  const curve = Array.from({ length: 121 }, (_, i) => start * (mask === 2 ? 1 : (to / start) ** (i / 120)) + (mask === 2 ? (i / 120) * (to - from) : 0)).map((v) => `${X(v).toFixed(1)} ${Y(f(v)).toFixed(1)}`);
  const first = r.map((v, i) => v * SECOND[i]);
  const paid = sum(BELIEF.map((p, i) => p * Math.log(q[i])));
  const honest = sum(BELIEF.map((p) => p * Math.log(p)));
  const [ab, aa] = [sum(first.map((v, i) => v * SECOND[i])), sum(first.map((v) => v * v))];
  const equal = Math.max(...beads) - Math.min(...beads) < 1e-9;
  return (
    <>
      <Choose names={NAMES} at={mask} on={setMask} label="The mask" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 340" className="art art--square" role="group" aria-label={`Beads on the curve of ${mask === 2 ? "the square" : "the logarithm"} at ${beads.map((v) => dec(v)).join(", ")}, and their centre of mass`}>
          <path className="axis" d={`M${L} ${Y(0).toFixed(1)}H${R}M${X(0).toFixed(1)} ${TOP}V${LOW}`} />
          <path className="ai-line" d={`M${curve.join("L")}`} />
          {beads.map((v, i) => (
            <Grip key={`${mask}-${i}`} svg={svg} x={Number(X(v).toFixed(1))} y={Number(Y(f(v)).toFixed(1))} now={Number(v.toFixed(3))} min={WINDOWS[mask][0]} max={mask === 1 ? 5 : WINDOWS[mask][1]} says={dec(v)} kind="a" label={`Bead ${i + 1}, with the weight ${dec(weights[i])}`} move={(px) => put(i, from + ((px - L) / (R - L)) * (to - from))} nudge={(d) => put(i, v + d * (mask === 1 ? 0.05 : 0.5))} />
          ))}
          <path className="guide" d={`M${X(c.at).toFixed(1)} ${Y(c.height).toFixed(1)}V${Y(c.curve).toFixed(1)}`} />
          <circle cx={X(c.at).toFixed(1)} cy={Y(c.curve).toFixed(1)} r={5} className="ai-open" pointerEvents="none" />
          <circle cx={X(c.at).toFixed(1)} cy={Y(c.height).toFixed(1)} r={8} className="ai-full--b" pointerEvents="none" />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          {mask === 0 && (
            <>
              <p>The beads are at the numbers {list(x, 1).replace(/\.0/g, "")}, all with the weight ¼, on the curve ln.</p>
              <p className="big">
                The product is {told(x.reduce((s, v) => s * v, 1), 4)}. {equal ? "" : `With the same sum it could be ${told((sum(x) / 4) ** 4)}.`}
              </p>
            </>
          )}
          {mask === 1 && (
            <>
              <p>The service believes in (0.5, 0.3, 0.2), and these are the weights. It states about {list(q)}. The beads are at the quotients, on the curve ln.</p>
              <p className="big">
                On average this adds about {dec(paid)} to the fixed sum, and the truth would add about {dec(honest)}.
              </p>
            </>
          )}
          {mask === 2 && (
            <>
              <p>
                The second list is <i>b</i> = (1, 2, 2), so the weights are 1/9, 4/9 and 4/9. The first is <i>a</i> = {list(first, 1).replace(/\.0/g, "")}. The beads are at the quotients, on the curve <i>x</i>².
              </p>
              <p className="big">
                (∑<i>ab</i>)² = {Number((ab * ab).toFixed(4))}, and ∑<i>a</i>² ∑<i>b</i>² = {Number((aa * 9).toFixed(4))}.
              </p>
            </>
          )}
          {equal && <p>All beads are at one place, and both sides are equal.</p>}
        </div>
      </div>
    </>
  );
}
