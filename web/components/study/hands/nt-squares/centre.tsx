"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import "./squares.css";
import "../../practice.css";

const W = 16;
const H = 10;
const U = 30;
const MOST = 4.4;
const DOTS = Array.from({ length: (W + 1) * (H + 1) }, (_, i) => [i % (W + 1), Math.floor(i / (W + 1))]);
const shown = (v: number) => String(Math.round(v * 100) / 100);

/** A circle on squared paper whose centre can be anywhere, and how many crossings are inside. */
export default function Centre() {
  const svg = useRef<SVGSVGElement>(null);
  const [{ x, y, r }, set] = useState({ x: 8, y: 5, r: 1.2 });
  // The whole circle stays on the sheet, so that nothing outside goes uncounted.
  const put = (x: number, y: number, r: number) => set({ x: Math.min(W - r, Math.max(r, x)), y: Math.min(H - r, Math.max(r, y)), r });
  const inside = DOTS.filter(([a, b]) => Math.hypot(a - x, b - y) < r - 1e-9);
  const marks = (of: number[][]) => of.map(([a, b]) => `M${a * U} ${b * U}h0`).join("");
  return (
    <>
      <svg ref={svg} viewBox={`-15 -15 ${W * U + 30} ${H * U + 30}`} className="art centre__sheet" role="group" aria-label="A circle on squared paper">
        <path className="sq__net" d={Array.from({ length: W + 1 }, (_, i) => `M${i * U} 0V${H * U}`).join("") + Array.from({ length: H + 1 }, (_, i) => `M0 ${i * U}H${W * U}`).join("")} />
        <circle cx={x * U} cy={y * U} r={r * U} className="sq__disc" />
        <path d={marks(DOTS)} className="sq__dots" style={{ strokeWidth: 4 }} />
        <path d={marks(inside)} className="sq__dots" style={{ strokeWidth: 9, stroke: "var(--other)" }} />
        <Grip svg={svg} x={x * U} y={y * U} now={Math.round(x * 100) / 100} min={0} max={W} says={`${shown(x)} to the right, ${shown(H - y)} up`} kind="a" label="Centre of the circle" move={(a, b) => put(a / U, b / U, r)} nudge={(d, upright) => (upright ? put(x, y - d * 0.05, r) : put(x + d * 0.05, y, r))} />
      </svg>
      <p>
        <b className="centre__n" aria-live="polite">
          {inside.length}
        </b>{" "}
        crossings inside
      </p>
      <p className="practice__acts">
        <label>
          Radius <input type="range" min={0.05} max={MOST} step={0.01} value={r} onChange={(e) => put(x, y, Number(e.target.value))} />
        </label>
        <button type="button" className="btn" onClick={() => put(Math.round(x), Math.round(y), r)}>
          Centre on a crossing
        </button>
      </p>
    </>
  );
}
