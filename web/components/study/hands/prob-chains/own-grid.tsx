"use client";

import { useState } from "react";
import { Dial } from "../geo-conics/parts";
import { chance, clashes, paint, upto } from "./chains";
import "./chains.css";

const S = 10, INK = ["#3f6b3a", "#b4552d", "#3b6a9b", "#d2a53a", "#7a4f8c", "#4fa3a0", "#a9bf6a", "#d08aa0", "#6b5b4b"];
/** Two colourings of a grid that get the same instructions. */
export default function OwnGrid() {
  const [q, colours] = useState(9);
  const [t, go] = useState(0);
  const [seed, set] = useState(1);
  const a = Array<number>(S * S).fill(0), b = a.map((_, i) => ((i % S) + Math.floor(i / S)) % 2), r = chance(seed * 10 + q);
  for (let i = 0; i < t; i++) { const cell = upto(r, S * S), c = upto(r, q); paint(a, S, cell, c); paint(b, S, cell, c); }
  const off = a.filter((c, i) => c !== b[i]).length, bad = clashes(a, S);
  const grid = (g: number[], says: string) => (
    <svg viewBox="0 0 202 202" className="art" role="img" aria-label={says}>
      {g.map((c, i) => <g key={i}><rect x={1 + 20 * (i % S)} y={1 + 20 * Math.floor(i / S)} width={19.4} height={19.4} fill={INK[c]} />{a[i] !== b[i] && <circle cx={10.7 + 20 * (i % S)} cy={10.7 + 20 * Math.floor(i / S)} r={3.4} fill="#fff" />}</g>)}
    </svg>
  );
  return (
    <>
      <div className="duo duo--even">{grid(a, `First colouring, ${bad} pairs of neighbours with equal colours`)}{grid(b, `Second colouring, different from the first in ${off} cells`)}</div>
      <div className="ch-do">
        {[1, 100, 1000].map((k) => <button key={k} type="button" className="btn" disabled={t + k > 30000} onClick={() => go(t + k)}>{k === 1 ? "One step" : `${k} steps`}</button>)}
        <button type="button" className="btn" onClick={() => { set(seed + 1); go(0); }}>Begin again</button>
      </div>
      <Dial id="ch-grid-q" label={`${q} colours.`} value={q} min={2} max={9} on={(v) => { colours(v); go(0); }} says={`${q} colours`} />
      <p aria-live="polite">After {t} {t === 1 ? "step" : "steps"} with the same instructions for both: the left grid has {bad} pairs of neighbours with equal colours, and the two grids differ in {off} cells (white dots).{off === 0 ? " From now on they are the same for ever." : ""}</p>
    </>
  );
}
