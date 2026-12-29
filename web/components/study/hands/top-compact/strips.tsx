"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { gaps, type Stretch } from "./gaps";
import "./strips.css";

const HALF = [28, 26];
const GIVEN = [
  { name: "a gap in each direction", v: [16, 76, 20, 83] },
  { name: "the upright ones are enough", v: [24, 76, 20, 83] },
];
const [L, TOP, S] = [170, 14, 300];
const X = (t: number) => L + (S * t) / 100;
const Y = (t: number) => TOP + S - (S * t) / 100;
const middle = ([a, b]: Stretch) => (a + b) / 2;
const dot = (v: number) => (v / 100).toFixed(2);

/** Two upright strips and two lying ones on a square. They cover it only if those of one direction do. */
export default function Strips() {
  const [v, set] = useState(GIVEN[0].v);
  const svg = useRef<SVGSVGElement>(null);
  const put = (i: number, to: number) => set(v.map((w, j) => (j === i ? clamp(Math.round(to), 0, 100) : w)));
  const stretch = (i: number): Stretch => [v[i] - HALF[i % 2], v[i] + HALF[i % 2]];
  const [free, side] = [gaps([stretch(0), stretch(1)]), gaps([stretch(2), stretch(3)])];
  const box = (i: number) => {
    const [a, b] = stretch(i).map((t) => clamp(t, 0, 100));
    return i < 2 ? { x: X(a), y: TOP, width: X(b) - X(a), height: S } : { x: L, y: Y(b), width: S, height: Y(a) - Y(b) };
  };
  const wide = (g: Stretch) => g[1] - g[0];
  const largest = (g: Stretch[]) => g.reduce((p, q) => (wide(q) > wide(p) ? q : p));
  const point = free.length && side.length ? [middle(largest(free)), middle(largest(side))] : null;
  return (
    <>
      <p>Move the two upright strips along the bottom, and the two lying ones along the side.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.v.join() === v.join())} on={(i) => set(GIVEN[i].v)} label="Four strips to begin with" />
      <svg ref={svg} viewBox="0 0 640 352" className="art strips" role="group" aria-label="A square and four strips">
        <rect className="frame" x={L} y={TOP} width={S} height={S} />
        {[0, 1, 2, 3].map((i) => (
          <rect key={i} className={i < 2 ? "up" : "lying"} {...box(i)} />
        ))}
        {free.map(([a, b]) => (
          <path key={a} className="free" d={`M${X(a) - 2} ${TOP + S + 8}H${X(b) + 2}`} />
        ))}
        {side.map(([a, b]) => (
          <path key={a} className="free" d={`M${L - 8} ${Y(a) + 2}V${Y(b) - 2}`} />
        ))}
        {point && (
          <>
            <path className="guide" d={`M${X(point[0])} ${TOP + S}V${Y(point[1])}H${L}`} />
            <circle className="missed" cx={X(point[0])} cy={Y(point[1])} r={6} />
          </>
        )}
        {[0, 1].map((i) => (
          <Grip key={i} svg={svg} x={X(v[i])} y={TOP + S + 22} now={v[i]} min={0} max={100} kind="a" label={`The ${i ? "second" : "first"} upright strip`} move={(x) => put(i, ((x - L) / S) * 100)} nudge={(d) => put(i, v[i] + 2 * d)} />
        ))}
        {[2, 3].map((i) => (
          <Grip key={i} svg={svg} x={L - 24} y={Y(v[i])} now={v[i]} min={0} max={100} kind="b" label={`The ${i === 3 ? "second" : "first"} lying strip`} move={(_, y) => put(i, ((TOP + S - y) / S) * 100)} nudge={(d) => put(i, v[i] + 2 * d)} />
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        {point ? (
          <>
            <p className="big">
              The point ({dot(point[0])}, {dot(point[1])}) lies in no strip.
            </p>
            <p>There is a gap below, and there is a gap at the side. Their two coordinates make a point that nobody covers.</p>
          </>
        ) : (
          <>
            <p className="big">The square is covered.</p>
            <p>{free.length ? "The lying strips do it alone: they cover the side." : side.length ? "The upright strips do it alone: they cover the bottom." : "Each direction does it alone. Two of the four strips are superfluous."}</p>
          </>
        )}
      </div>
    </>
  );
}
