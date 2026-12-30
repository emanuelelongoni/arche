"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { along, type Point } from "./squares";
import "./squares.css";

const CASES: { n: number; from: Point }[] = [
  { n: 5, from: { x: 11, y: 2, t: 5 } },
  { n: 13, from: { x: 61, y: 6, t: 17 } },
  { n: 10, from: { x: 239, y: 123, t: 85 } },
];
const part = (v: number, t: number) => (t === 1 ? String(v) : `${v}/${t}`).replace("-", "−");
const say = ({ x, y, t }: Point) => `(${part(x, t)}, ${part(y, t)})`;
const GRID = [-4, -3, -2, -1, 0, 1, 2, 3, 4];

/** A circle, a point with fractional coordinates on it, and a line through a crossing. */
export default function Line() {
  const [c, choose] = useState(0);
  const { n, from } = CASES[c];
  const [path, setPath] = useState<Point[]>([from]);
  const [to, setTo] = useState<[number, number] | null>(null);
  const now = path[path.length - 1];
  const begin = (i: number) => (choose(i), setPath([CASES[i].from]), setTo(null));
  const u = 27;
  const xy = ({ x, y, t }: Point) => [(x / t) * u, (-y / t) * u];
  const same = to && now.t === 1 && now.x === to[0] && now.y === to[1];
  const hit = to && !same ? along(now, to, n) : null;
  const touches = hit && hit.to.x === now.x && hit.to.y === now.y && hit.to.t === now.t;
  const p = xy(now);
  const q = hit && xy(hit.to);
  return (
    <>
      <Choose names={CASES.map((v) => `x² + y² = ${v.n}`)} at={c} on={begin} label="The circle" />
      <div className="duo">
        <svg viewBox="-125 -125 250 250" className="art sq__small" role="group" aria-label={`The circle x² + y² = ${n} on squared paper`}>
          {GRID.map((v) => (
            <path key={v} d={`M${v * u} -118V118M-118 ${v * u}H118`} className="sq__net" />
          ))}
          <circle r={Math.sqrt(n) * u} className="sq__ring" />
          {q && <path d={`M${p[0]} ${p[1]}L${q[0]} ${q[1]}M${p[0]} ${p[1]}L${to![0] * u} ${-to![1] * u}`} className="sq__ray" pointerEvents="none" />}
          {GRID.flatMap((a) =>
            GRID.map((b) => (
              <g key={`${a} ${b}`} role="button" tabIndex={Math.abs(a * a + b * b - n) <= n ? 0 : -1} aria-label={`Crossing (${a}, ${b})`} className="sq__key" onClick={() => setTo([a, b])} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), setTo([a, b]))}>
                <rect x={a * u - u / 2} y={-b * u - u / 2} width={u} height={u} className="hit" />
                <circle cx={a * u} cy={-b * u} r={to && to[0] === a && to[1] === b ? 5.5 : 2.2} className="sq__crossing" />
              </g>
            )),
          )}
          {q && <circle cx={q[0]} cy={q[1]} r={6} className="sq__end" pointerEvents="none" />}
          <circle cx={p[0]} cy={p[1]} r={6} className="sq__now" pointerEvents="none" />
        </svg>
        <div className="duo__say" style={{ "--say": "15em" } as React.CSSProperties}>
          <p>
            You are at {say(now)}. {now.t === 1 ? `Both are integers: ${n} = ${Math.abs(now.x)}² + ${Math.abs(now.y)}².` : "Touch a crossing. The line through it leads to a second point."}
          </p>
          <p aria-live="polite">
            {same && "You stand on this crossing. Choose another one."}
            {hit && `The square of the distance to (${to!.join(", ").replaceAll("-", "−")}) is ${part(hit.next, now.t)}, ${hit.next < now.t ? "less than 1" : hit.next === now.t ? "exactly 1" : "more than 1"}. ${touches ? "This line only touches the circle, and there is no second point. Choose another crossing." : `The new denominator divides ${hit.next}. The second point is ${say(hit.to)}.`}`}
          </p>
          <p>
            Lines so far: {path.length - 1}
          </p>
          <div className="choose">
            <button type="button" disabled={!hit || touches || hit.to.t > 1e5} onClick={() => hit && (setPath([...path, hit.to]), setTo(null))}>
              Go there
            </button>
            <button type="button" onClick={() => begin(c)}>
              Begin again
            </button>
          </div>
        </div>
      </div>
    </>
  );
}
