"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { preimage, type Curve } from "./preimage";
import "./opens.css";

const GIVEN: { name: string; c: Curve }[] = [
  { name: "a hill and a valley", c: { at: [0.5, 3, 2, 0.5, 2.5], after: 2, torn: false } },
  { name: "torn at 2", c: { at: [0.5, 1, 1.5, 2.5, 3], after: 3, torn: true } },
  { name: "always the same", c: { at: [2, 2, 2, 2, 2], after: 2, torn: false } },
];
const [W, H, BASE] = [640, 416, 340];
const X = (x: number) => 80 + x * 120;
const Y = (v: number) => BASE - v * 76;
const half = (v: number) => clamp(Math.round(v * 10) / 10, 0, 4);

/** The reader's own function and an interval V of heights. On the axis stand the places that land in V. */
export default function OwnCurve() {
  const svg = useRef<SVGSVGElement>(null);
  const [c, put] = useState(GIVEN[1].c);
  const [[lo, hi], strip] = useState([0.8, 2]);
  const pieces = preimage(c, lo, hi);
  const kept = pieces.find((p) => p.last && p.to === 2);
  const tear = c.torn && c.after !== c.at[2];
  const height = (i: number) => (py: number) => put({ ...c, at: c.at.map((v, j) => (j === i ? half((BASE - py) / 76) : v)), after: i === 2 && !c.torn ? half((BASE - py) / 76) : c.after });
  const edge = (which: 0 | 1, v: number) => {
    const n = half(v);
    strip(which ? [lo, Math.max(n, half(lo + 0.2))] : [Math.min(n, half(hi - 0.2)), hi]);
  };
  const left = `M0 ${Y(c.at[0])}L${[0, 1, 2].map((i) => `${X(i)} ${Y(c.at[i])}`).join("L")}`;
  const right = `${[3, 4].map((i) => `${X(i)} ${Y(c.at[i])}`).join("L")}L${W} ${Y(c.at[4])}`;
  return (
    <>
      <p>Pull the curve at its points, and pull the two edges of V. Below, on the axis, stands the set of all places that land in V.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.c.torn === c.torn && g.c.after === c.after && g.c.at.join() === c.at.join())} on={(i) => put(GIVEN[i].c)} label="A curve to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art" role="group" aria-label="A curve, the set V, and where the curve lands in it">
          <rect className="strip" x={0} y={Y(hi)} width={W} height={Y(lo) - Y(hi)} />
          {[lo, hi].map((v, i) => (
            <path key={i} className="strip__edge" d={`M0 ${Y(v)}H${W}`} />
          ))}
          <path className="axis" d={`M0 ${BASE + 26}H${W}`} />
          <path className="graph" d={c.torn ? `${left}M${X(2)} ${Y(c.after)}L${right}` : `${left}L${right}`} />
          {pieces.map((p, i) => {
            const [a, b] = [Math.max(X(p.from), 0), Math.min(X(p.to), W)];
            return (
              <g key={i}>
                <path className="landing" d={`M${a} ${BASE + 26}H${b}`} />
                {p.from > -Infinity && <circle className={`landing${p.first ? " landing--in" : ""}`} cx={a} cy={BASE + 26} r={7} />}
                {p.to < Infinity && <circle className={`landing${p.last ? " landing--in" : ""}`} cx={b} cy={BASE + 26} r={p.last ? 9 : 7} />}
              </g>
            );
          })}
          {[lo, hi].map((v, i) => (
            <Grip key={i} svg={svg} x={24} y={Y(v)} now={v} min={i ? half(lo + 0.2) : 0} max={i ? 4 : half(hi - 0.2)} kind="b" label={i ? "The upper edge of V" : "The lower edge of V"} move={(_, py) => edge(i as 0 | 1, (BASE - py) / 76)} nudge={(d) => edge(i as 0 | 1, v + d / 10)} />
          ))}
          {c.at.map((v, i) => (
            <Grip key={i} svg={svg} x={X(i)} y={Y(v)} now={v} min={0} max={4} kind="a" label={`The value at ${i}`} move={(_, py) => height(i)(py)} nudge={(d) => height(i)(BASE - (v + d / 10) * 76)} />
          ))}
          {c.torn && <Grip svg={svg} x={X(2)} y={Y(c.after)} now={c.after} min={0} max={4} kind="b" label="The height just after 2" move={(_, py) => put({ ...c, after: half((BASE - py) / 76) })} nudge={(d) => put({ ...c, after: half(c.after + d / 10) })} />}
          <text x={W - 26} y={(Y(lo) + Y(hi)) / 2 + 7} className="cap">
            V
          </text>
          {[0, 1, 2, 3, 4].map((i) => (
            <text key={i} x={X(i)} y={H - 6}>
              {i}
            </text>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            f<sup>−1</sup>(V) {kept ? "is not open." : !pieces.length ? "is empty, so it is open." : "is open."}
          </p>
          <p>
            {kept
              ? `The place 2 lands in V, at the height ${dec(c.at[2], 1)}. But just to the right of 2 the curve is near the height ${dec(c.after, 1)}. So no interval around 2 lands in V, and this V has noticed the tear.`
              : tear
                ? "The curve is torn at 2, but this V does not notice it. Find one that contains the value at 2 and keeps away from the other height there."
                : pieces.length
                  ? `${pieces.length === 1 ? "It is one interval" : `It consists of ${pieces.length} intervals`} without ends. Whatever V you name, it will be so, for this curve has no tear.`
                  : "The curve does not come to these heights."}
          </p>
        </div>
      </div>
    </>
  );
}
