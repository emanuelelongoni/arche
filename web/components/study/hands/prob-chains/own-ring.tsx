"use client";

import { useState } from "react";
import { Dial } from "../geo-conics/parts";
import { dec } from "../numbers";
import { distance, ring } from "./chains";
import "./chains.css";

/** A ring of places: the chances after t steps, and what is left of the waves. */
export default function OwnRing() {
  const [half, size] = useState(5);
  const [t, wait] = useState(4);
  const n = 2 * half + 1, p = ring(n, t), d = distance(p, p.map(() => 1 / n)), top = Math.max(...p);
  const waves = Array.from({ length: half }, (_, i) => Math.cos((2 * Math.PI * (i + 1)) / n) ** t);
  const row = [...p.slice(half + 1), ...p.slice(0, half + 1)], pct = (v: number) => (v > 0 && v < 0.005 ? "less than 0.005" : `about ${dec(v, 2)}`);
  const x = (i: number) => 205 + ((i <= half ? i : i - n) * 380) / n, w = (k: number) => 205 + ((k - (half - 1) / 2) * 380) / half;
  return (
    <>
      <svg viewBox="0 0 410 300" className="art ch-mid" role="img" aria-label={`Chances on ${n} places after ${t} steps, from left to right with the start in the middle, rounded to three decimals: ${row.map((v) => dec(v, 3)).join(", ")}. The numbers by which the waves have been multiplied, with their signs, rounded to three decimals: ${waves.map((v) => dec(v, 3)).join(", ")}`}>
        {p.map((v, i) => <rect key={i} className={i ? "ch-fa" : "ch-fb"} x={(x(i) - 150 / n).toFixed(1)} width={(300 / n).toFixed(1)} y={(120 - (100 * v) / top).toFixed(1)} height={((100 * v) / top).toFixed(1)} />)}
        <path className="ch-axis" d="M10 120H400" />
        <path className="ch-axis" strokeDasharray="4 5" d={`M10 ${(120 - 100 / n / top).toFixed(1)}H400`} />
        <text className="ch-text" x={205} y={141}>the chances</text>
        <path className="ch-axis" d="M10 215H400" />
        {waves.map((v, k) => <rect key={k} className={v < 0 ? "ch-fb" : "ch-fa"} x={(w(k) - Math.min(9, 130 / half)).toFixed(1)} width={(2 * Math.min(9, 130 / half)).toFixed(1)} y={(v < 0 ? 215 : 215 - 50 * v).toFixed(1)} height={(50 * Math.abs(v)).toFixed(1)} />)}
        <text className="ch-text" x={205} y={287}>the waves</text>
      </svg>
      <Dial id="ch-ring-t" label={`After ${t} ${t === 1 ? "step" : "steps"}.`} value={t} min={0} max={400} on={wait} says={`${t} steps`} />
      <Dial id="ch-ring-n" label={`${n} places on the ring.`} value={half} min={1} max={15} on={size} says={`${n} places`} />
      <p aria-live="polite">Above are the chances to be at each place, with the start in the middle. The dashed line shows equal chances. Below is what is left of the waves 1 to {half}. The greatest difference that any set of places has from its share is {pct(100 * d)} percentage points. The largest wave has kept {pct(100 * Math.max(...waves.map(Math.abs)))} percent of its size.</p>
    </>
  );
}
