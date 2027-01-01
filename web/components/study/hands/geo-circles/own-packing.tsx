"use client";

import { useMemo, useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { Choose } from "../kit";
import { seen } from "../geo-triangle/seen";
import "../geo-triangle/triangle.css";
import { centre, circle, line, packing, radius, straight, times, trace, type V } from "./round";

const START: { name: string; first: readonly [V, V, V, V]; s: number }[] = [
  { name: "two halves", first: [times(-1, circle([0, 0], 1)), circle([-0.5, 0], 0.5), circle([0.5, 0], 0.5), circle([0, 2 / 3], 1 / 3)], s: 190 },
  { name: "two lines", first: [line([0, 1], -1), line([0, -1], -1), circle([-1, 0], 1), circle([1, 0], 1)].map((k, i) => (i < 2 ? times(-1, k) : k)) as unknown as readonly [V, V, V, V], s: 100 },
];

/** Filling all gaps, step by step. */
export default function OwnPacking() {
  const [i, choose] = useState(0);
  const [n, go] = useState(3);
  const { first, s } = START[i];
  const v = seen(s);
  const all = useMemo(() => packing(first, n, 0.8 / s), [first, n, s]);
  const curvatures = [...new Set(all.map((k) => Math.round(k[0])))].sort((a, b) => a - b);
  const small = curvatures.filter((k) => k <= 60);
  const rest = [...new Set(curvatures.map((k) => ((k % 12) + 12) % 12))].sort((a, b) => a - b);
  return (
    <>
      <Choose names={START.map((x) => x.name)} at={i} on={choose} label="The beginning" />
      <Dial id="packing-steps" label={<>Steps: {n}</>} value={n} min={0} max={7} on={go} says={String(n)} />
      <Sheet says="Circles that touch each other, with one over the radius written into the larger ones">
        {all.map((k, j) => <path key={j} className={straight(k) || k[0] < 0 ? "with" : "coin"} d={trace(v, k)} />)}
        {all.map((k, j) => { if (k[0] < 0.5) return null; const r = radius(k) * v.s; const c = centre(k); const f = Math.min(24, Math.round(r * 0.8)); return f < 9 ? null : <text key={j} x={v.x(c)} y={v.y(c) + f * 0.35} textAnchor="middle" fontSize={f} fill="var(--ink-2)">{Math.round(k[0])}</text>; })}
      </Sheet>
      <div className="duo__say" aria-live="polite">
        <p>Curvatures up to 60 after {n} {n === 1 ? "step" : "steps"}: {small.join(", ")}.</p>
        <p>Remainders of all curvatures in the picture after division by 12: {rest.join(", ")}.</p>
      </div>
    </>
  );
}
