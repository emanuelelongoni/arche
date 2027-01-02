"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { mul, read, turn, view, type Quat, type Vec } from "./space";
import "./centres.css";

const [I, J, K]: Vec[] = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
const AXES: Vec[] = [I, J, K, [1, 1, 1]];
const AXIS = ["about i", "about j", "about k", "about (1, 1, 1)"];
const ANGLES = [60, 90, 120, 180];
const TIMES = ["60°", "90°", "120°", "180°"];
const num = (v: number) => (Math.abs(v - Math.round(v)) < 5e-4 ? String(Math.abs(Math.round(v))) : Math.abs(v).toFixed(3).replace(/0+$/, ""));
/** A quaternion in words, with three decimals. */
export const words = (q: Quat) => {
  const parts = q.map((v, i) => ({ v, n: ["", "i", "j", "k"][i] })).filter(({ v }) => Math.abs(v) > 5e-4);
  return parts.map(({ v, n }, i) => `${v < 0 ? (i ? " − " : "−") : i ? " + " : ""}${n && num(v) === "1" ? "" : num(v)}${n}`).join("") || "0";
};
const line = (v: Vec, r = 1) => {
  const [x, y] = view(v, 30);
  return `M150 150L${(150 + 112 * r * x).toFixed(1)} ${(150 - 112 * r * y).toFixed(1)}`;
};
const degrees = (a: number) => (Math.abs(a - Math.round(a)) < 1e-6 ? `${Math.round(a)}°` : `about ${a.toFixed(1)}°`);

/** Two turns, one after the other, by one product of quaternions. */
export default function Quaternions() {
  const [first, setFirst] = useState([1, 1]);
  const [then, setThen] = useState([0, 1]);
  const p = turn(AXES[then[0]], ANGLES[then[1]]);
  const q = turn(AXES[first[0]], ANGLES[first[1]]);
  const [pq, qp] = [mul(p, q), mul(q, p)];
  const r = read(pq);
  const big = r.axis ? Math.max(...r.axis.map(Math.abs)) : 1;
  const alike = pq.every((x, i) => Math.abs(x - qp[i]) < 1e-9);
  const opposite = pq.every((x, i) => Math.abs(x + qp[i]) < 1e-9);
  return (
    <>
      <p>First turn</p>
      <Choose names={AXIS} at={first[0]} on={(i) => setFirst([i, first[1]])} label="Axis of the first turn" />
      <Choose names={TIMES} at={first[1]} on={(i) => setFirst([first[0], i])} label="Angle of the first turn" />
      <p>Second turn</p>
      <Choose names={AXIS} at={then[0]} on={(i) => setThen([i, then[1]])} label="Axis of the second turn" />
      <Choose names={TIMES} at={then[1]} on={(i) => setThen([then[0], i])} label="Angle of the second turn" />
      <div className="duo">
        <svg viewBox="0 0 300 200" className="art axes" role="img" aria-label="The axes of the two turns and of the result">
          {[I, J, K].map((v, i) => {
            const [x, y] = view(v, 30);
            return (
              <g key={i}>
                <path d={line(v)} />
                <text x={150 + 130 * x} y={157 - 130 * y}>
                  {"ijk"[i]}
                </text>
              </g>
            );
          })}
          <path className="given" d={line(turn(AXES[first[0]], 180).slice(1) as Vec, 0.8)} />
          <path className="given" d={line(turn(AXES[then[0]], 180).slice(1) as Vec, 0.8)} />
          {r.axis && <path className="result" d={line(r.axis, 0.9)} />}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "21em" } as React.CSSProperties}>
          <p>The first belongs to {words(q)}.</p>
          <p>The second belongs to {words(p)}.</p>
          <p>Second times first: {words(pq)}.</p>
          <p>{r.axis ? `This turns by ${degrees(r.angle)} about the axis (${r.axis.map((x) => (x / big < -5e-4 ? "−" : "") + num(x / big)).join(", ")}).${pq[0] < -1e-9 ? " For this the sign of the whole quaternion was changed, so that its real part is positive." : ""}` : "This moves nothing."}</p>
          <p>In the other order: {words(qp)}. {alike ? "The same." : opposite ? "The other sign, but the same rotation." : "Another rotation."}</p>
          <p>The coefficients of the quaternions and the numbers of the axis are rounded to three decimals. The products and the angle are calculated from unrounded values.</p>
        </div>
      </div>
    </>
  );
}
