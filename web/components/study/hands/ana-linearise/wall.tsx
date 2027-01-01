"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Axes, Board, plane } from "../ana-plane/parts";
import type { Pair } from "../ana-plane/two";
import { inside, wall } from "./sums";

const p = plane(230, 300, 135);
const FOOT = Array.from({ length: 61 }, (_, i): Pair => [(i - 30) / 18, ((i - 30) / 18) ** 2]);
const turn = (a: number, r: number): Pair => [r * Math.cos((a * Math.PI) / 180), r * Math.sin((a * Math.PI) / 180)];

/** The wall over the parabola: the reader turns a line, and names a distance that is to be safe for all lines. */
export default function Wall() {
  const [{ angle, ring }, set] = useState({ angle: 45, ring: 0.5 });
  const box = useRef<SVGSVGElement>(null);
  const hit = wall(angle);
  const bad = inside(ring);
  const [ex, ey] = p.at(turn(angle, 1.55));
  const [rx, ry] = p.at([0, -ring]);
  const aim = (a: number) => set((s) => ({ ...s, angle: ((Math.round(a) % 180) + 180) % 180 }));
  const wide = (r: number) => set((s) => ({ ...s, ring: clamp(Math.round(r * 100) / 100, 0.05, 0.7) }));
  return (
    <div className="duo">
      <Board box={box} label="The foot of the wall from above, a line through 0, and a ring round 0" over={
        <>
          <Grip svg={box} x={ex} y={ey} now={angle} min={0} max={179} says={`${angle} degrees`} kind="a" label="Turn the line" move={(x, y) => { const [u, v] = p.back(x, y); aim((Math.atan2(v, u) * 180) / Math.PI); }} nudge={(d) => aim(angle + d)} />
          <Grip svg={box} x={rx} y={ry} now={ring} min={0.05} max={0.7} kind="b" label="The distance that is to be safe" move={(x, y) => wide(-p.back(x, y)[1])} nudge={(d, upright) => wide(ring + (upright ? -d : d) / 20)} />
        </>
      }>
        <Axes p={p} />
        <circle cx={230} cy={300} r={ring * 135} className="pl-fill" />
        <path className="pl-warn" d={p.path(FOOT)} />
        <path className="pl-line pl-line--a" d={p.path([turn(angle, -4), turn(angle, 4)])} />
        <circle cx={230} cy={300} r={5} className="hole" />
        {hit && hit.far < 3 && <circle cx={p.at(hit.at)[0]} cy={p.at(hit.at)[1]} r={7} className="found" />}
      </Board>
      <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
        <p className="big">{hit ? `On your line the ground is flat up to the distance ${hit.far < 0.1 ? dec(hit.far, 4) : hit.far > 100 ? Math.round(hit.far) : dec(hit.far)}.` : "Your line never meets the wall."}</p>
        <p>{angle === 0 ? "It is the axis that touches the parabola at 0. Now tilt it by one degree." : hit ? "Turn it towards the horizontal axis, and the wall comes nearer." : "Now turn it."}</p>
        <p>
          Pull the ring to a distance that is to be safe for <i>all</i> lines. You say {dec(ring)}. But on the line with the angle {Number.isInteger(bad) ? bad : dec(bad, 2)}° the wall stands at the distance {dec(wall(bad)!.far, 3)}.
        </p>
      </div>
    </div>
  );
}
