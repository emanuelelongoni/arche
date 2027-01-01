"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { area, rim, rows } from "./skew";
import "../lin-wedge/wedge.css";

const factor = (k: number) => 2 ** (k / 2);
const show = (k: number) => dec(factor(k), 2);

/** The image of the unit ball under a symplectic matrix, seen as shadows on three planes. */
export default function Tube() {
  const [a, setA] = useState(0);
  const [b, setB] = useState(0);
  const [w, setW] = useState(0);
  const R = rows(factor(a), factor(b), (w * Math.PI) / 180);
  const planes: [string, string, number, number][] = [["q₁", "p₁", 0, 2], ["q₂", "p₂", 1, 3], ["q₁", "q₂", 0, 1]];
  const S = 15;
  return (
    <>
      <p>
        Stretch <i>q</i><sub>1</sub> by <Scrub value={a} min={-4} max={4} label="The factor for q1" show={show} on={setA} /> and <i>p</i><sub>1</sub> by the inverse, stretch <i>q</i><sub>2</sub> by <Scrub value={b} min={-4} max={4} label="The factor for q2" show={show} on={setB} /> and <i>p</i><sub>2</sub> by the inverse. Then turn the two places by <Scrub value={w} min={-90} max={90} step={5} px={5} label="The angle" show={(v) => `${v < 0 ? "−" : ""}${Math.abs(v)}°`} on={setW} />, and the two momenta by the same angle.
      </p>
      <div style={{ display: "grid", gridTemplateColumns: "repeat(3, minmax(0, 1fr))", gap: 8, textAlign: "center" }} aria-live="polite">
        {planes.map(([x, y, i, j]) => (
          <div key={x + y}>
            <svg viewBox="-66 -66 132 132" className="lw" role="img" aria-label={`The shadow on the plane of ${x} and ${y}`}>
              <path className="g" d="M-66 0H66M0 -66V66" />
              <path className="sheet" d={`M${rim(R[i], R[j]).map(([u, v]) => `${(u * S).toFixed(1)} ${(-v * S).toFixed(1)}`).join("L")}Z`} />
              <circle r={S} fill="none" className="g" stroke="var(--other)" strokeDasharray="4 3" />
              <text x={56} y={16}>{x}</text>
              <text x={14} y={-54}>{y}</text>
            </svg>
            <p>area {dec(area(R[i], R[j]))} · π</p>
          </div>
        ))}
      </div>
      <p>The dashed circle is the edge of the shadow that the ball had before. Which of the three areas can you make smaller than π?</p>
    </>
  );
}
