"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Axes, Board, plane } from "../ana-plane/parts";
import type { Pair } from "../ana-plane/two";
import { PROFILES, edgeOf, hill, onCircle } from "./areas";
import "./integral.css";

const LEVELS = [0.02, 0.1, 0.25, 0.45, 0.65, 0.85];

/** A profile, put across itself: the hill from above, with its contour lines, and a point that is led round. */
export default function Round() {
  const [{ i, at }, set] = useState({ i: 1, at: [0.6, 0] as Pair });
  const box = useRef<SVGSVGElement>(null);
  const f = PROFILES[i];
  const p = plane(230, 200, 180 / f.reach);
  const r = Math.hypot(...at);
  const [lo, hi] = onCircle(f, r);
  const level = hi - lo < 0.005;
  const go = (x: number, y: number) => set((s) => ({ ...s, at: [clamp(Math.round(x * 20) / 20, -1.5, 1.5), clamp(Math.round(y * 20) / 20, -1.1, 1.1)] }));
  const [x, y] = p.at(at);
  const ring = (at: (angle: number) => number) => `${p.path(Array.from({ length: 120 }, (_, k): Pair => { const a = (k * Math.PI) / 60; const d = at(a); return [d * Math.cos(a), d * Math.sin(a)]; }))}Z`;
  return (
    <>
      <p>Put another curve across itself in place of the bell. You see the hill from above. Lead the point round the centre.</p>
      <Choose names={PROFILES.map((o) => o.name)} at={i} on={(k) => set((s) => ({ ...s, i: k }))} label="The curve" />
      <div className="duo">
        <Board box={box} label={`The hill of ${f.name} from above`} over={<Grip svg={box} x={x} y={y} now={at[0]} min={-1.5} max={1.5} says={`(${dec(at[0])}, ${dec(at[1])})`} kind="b" label="A point under the hill" move={(u, v) => go(...p.back(u, v))} nudge={(d, up) => (up ? go(at[0], at[1] + d / 20) : go(at[0] + d / 20, at[1]))} />}>
          <Axes p={p} />
          {LEVELS.map((c) => (
            <path key={c} className="hill-1" d={ring((a) => edgeOf(f, c, a))} />
          ))}
          <path className="pl-line pl-line--b pl-line--dash" d={ring(() => r)} />
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">Over your point the hill is {dec(hill(f, ...at))} high.</p>
          <p>
            {r === 0
              ? "You are in the centre."
              : i === 0
                ? `And so it is everywhere on the broken circle. A ring has one height, and the rings give the volume ${f.volume}.`
                : level
                  ? `On this circle the hill has nearly the same height everywhere. Go further out.`
                  : `But on the broken circle the heights go from ${dec(lo)} to ${dec(hi)}. A ring does not have one height, and cutting in rings does not help.`}
          </p>
          <p>{i === 0 ? "Compare it with the others: each of them can be cut in slices too, but only this one in rings." : `The slices work here as well. The curve has the area ${f.area}, so the volume is ${f.area} · ${f.area} = ${f.volume}. For the bell nobody knew the area, and there the rings tell it.`}</p>
        </div>
      </div>
    </>
  );
}
