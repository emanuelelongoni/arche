"use client";

import { useRef, useState } from "react";
import { Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { size, w, walk, type Z } from "./zeros-win";
import "./deriv.css";

const [C, U] = [230, 88]; // the left picture reaches 2.5 to each side
const R = 200;
/** The whole plane of w in a disc: 0 in the middle, the circle |w| = 1 at half the radius. */
const inDisc = ([x, y]: Z): Z => {
  const s = Math.hypot(x, y);
  return [C + (x / (1 + s)) * R, C - (y / (1 + s)) * R];
};
const at = ([x, y]: Z) => (y === 0 ? dec(x, 1) : x === 0 ? `${dec(y, 1)}i` : `${dec(x, 1)} ${y < 0 ? "−" : "+"} ${dec(Math.abs(y), 1)}i`);

/** The reader pulls the start in the plane. On the left the walk jumps about, on the right it is squared. */
export default function Nearer() {
  const [z, set] = useState<Z>([-0.2, 1.1]);
  const [n, setN] = useState(3);
  const svg = useRef<SVGSVGElement>(null);
  const put = (x: number, y: number) => set([clamp(Math.round(x * 10) / 10, -2.4, 2.4) || 0, clamp(Math.round(y * 10) / 10, -2.4, 2.4) || 0]);
  const points = walk(z, n);
  const zero = z[1] === 0 && Math.abs(z[0]) === 1;
  const broken = points.length <= n;
  const seen = points.filter((p) => size(p) < 40);
  const onB = z[0] === 1 && z[1] === 0;
  const ws = onB ? [] : points.map(w).filter((v) => size(v) < 1e9);
  const sizes = ws.slice(0, 4).map((v) => (size(v) > 1000 ? "more than 1000" : dec(size(v), size(v) < 0.01 ? 4 : 2)));
  const angle = (v: Z) => Math.round(((Math.atan2(v[1], v[0]) * 180) / Math.PI + 360) % 360) % 360;
  return (
    <>
      <p>
        The zeros are −1 and 1. Pull the start in the left picture, and let the walk make <Scrub value={n} min={0} max={8} px={22} label="Number of steps" on={setN} /> {n === 1 ? "step" : "steps"}.
      </p>
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label="The plane with the two zeros and the walk">
          <defs>
            <clipPath id="nearer-view">
              <rect x={10} y={10} width={440} height={440} />
            </clipPath>
          </defs>
          <rect className="pane-edge" x={10} y={10} width={440} height={440} />
          <path className="guide" d={`M${C} 10V450`} />
          <g clipPath="url(#nearer-view)">
            <path className="hop hop-a" d={`M${seen.map(([x, y]) => `${(C + x * U).toFixed(1)} ${(C - y * U).toFixed(1)}`).join("L")}`} />
            {seen.map(([x, y], k) => (
              <circle key={k} className="dot-a" cx={C + x * U} cy={C - y * U} r={5} />
            ))}
          </g>
          {[-1, 1].map((v) => (
            <g key={v}>
              <circle className={z[0] * v > 0 ? "found" : "hole"} cx={C + v * U} cy={C} r={9} />
              <text x={C + v * U} y={C + 34} textAnchor="middle">{dec(v, 0)}</text>
            </g>
          ))}
          <Grip svg={svg} x={C + z[0] * U} y={C - z[1] * U} now={z[0]} min={-2.4} max={2.4} says={at(z)} kind="b" label="The start" move={(x, y) => put((x - C) / U, (C - y) / U)} nudge={(d, up) => (up ? put(z[0], z[1] + d / 10) : put(z[0] + d / 10, z[1]))} />
        </svg>
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label="The same walk, seen by w">
          <circle className="pane-edge" cx={C} cy={C} r={R} />
          <circle className="guide" cx={C} cy={C} r={R / 2} />
          <path className="hop hop-a" d={ws.length ? `M${ws.map((v) => inDisc(v).map((c) => c.toFixed(1)).join(" ")).join("L")}` : ""} />
          {ws.map((v, k) => {
            const [x, y] = inDisc(v);
            return <circle key={k} className={k ? "dot-a" : "dot-b"} cx={x} cy={y} r={k ? 5 : 8} />;
          })}
          <text x={C} y={C + 26} textAnchor="middle">−1</text>
          <text x={C + R / 2 + 8} y={C + 6}>|w| = 1</text>
        </svg>
      </div>
      <p className="cap">On the right the same walk, seen by w. The zero −1 is the middle, the zero 1 is far outside, at the rim. The dotted circle is the dotted line.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
        <p className="big">
          {zero ? "You begin at a zero, and nothing moves." : z[0] < 0 ? "−1 is nearer, and the walk goes there." : z[0] > 0 ? "1 is nearer, and the walk goes there." : broken ? (points.length === 1 ? "At 0 no step can be made." : `After ${points.length === 2 ? "one step" : `${points.length - 1} steps`} the walk is at 0, and breaks off.`) : "Equally far from both: the walk stays on the line."}
        </p>
        {!zero && z[0] !== 0 && (
          <p>
            From {at(z)} on, the size of <i>w</i> is {sizes.join(", ")}{n > 3 ? ", … " : ". "}Each is the square of the one before.
          </p>
        )}
        {z[0] === 0 && (
          <p>
            The size of <i>w</i> is 1 and stays 1. Its angle is {ws.slice(0, 6).map((v) => `${angle(v)}°`).join(", ")}{n > 5 && !broken ? ", … " : ". "}Each is twice the one before, up to whole turns{broken ? "." : " and rounding."}
          </p>
        )}
        {!zero && z[0] !== 0 && Math.abs(z[0]) <= 0.3 && <p>You are close to the line in the middle. So the size begins near 1, and the walk takes some steps before one sees where it goes.</p>}
      </div>
    </>
  );
}
