"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import type { P3 } from "./band";
import { arc, reach, wild } from "./ball";
import "./arcs.css";

const PIECES = [4, 8, 16, 32, 64];
const [CX, CY, R] = [320, 160, 140];
const [L, W, Y] = [80, 480, 340];

/** A loop on a sphere, cut into pieces, and arcs of great circles in their place. */
export default function Arcs() {
  const [i, setI] = useState(0);
  const [turn, setTurn] = useState(4);
  const svg = useRef<SVGSVGElement>(null);
  const move = (v: number) => setTurn(clamp(Math.round(v), 0, 24));
  const n = PIECES[i];
  const far = reach(n);
  const a = (turn * Math.PI) / 12;
  const see = ([x, y, z]: P3): P3 => {
    const [u, v] = [x * Math.cos(a) - y * Math.sin(a), x * Math.sin(a) + y * Math.cos(a)];
    return [u, z * 0.94 + v * 0.34, z * 0.34 - v * 0.94];
  };
  /** A curve on the sphere as two paths, in front and behind. */
  const paths = (p: P3[]) => {
    const q = p.map(see);
    const out = ["", ""];
    for (let k = 1; k < q.length; k++) {
      const [b, c] = [q[k - 1], q[k]];
      out[b[2] + c[2] >= 0 ? 0 : 1] += `M${(CX + R * b[0]).toFixed(1)} ${(CY - R * b[1]).toFixed(1)}L${(CX + R * c[0]).toFixed(1)} ${(CY - R * c[1]).toFixed(1)}`;
    }
    return out;
  };
  const loop = paths(Array.from({ length: 641 }, (_, k) => wild(k / 640)));
  const arcs = paths(Array.from({ length: n }, (_, k) => Array.from({ length: 16 }, (_, j) => arc(wild(k / n), wild((k + 1) / n), j / 16))).flat().concat([wild(0)]));
  return (
    <>
      <p>The thin line is a loop on a sphere. Cut its time into equal parts, and put a short arc of a great circle in the place of each piece. Pull the point to turn the sphere.</p>
      <Choose names={PIECES.map((k) => `${k} pieces`)} at={i} on={setI} label="How many pieces" />
      <svg ref={svg} viewBox="0 0 640 370" className="art arcs" role="group" aria-label="A loop on a sphere, and arcs in its place">
        <circle className="ball" cx={CX} cy={CY} r={R} />
        <path className="loop behind" d={loop[1]} />
        <path className="arc behind" d={arcs[1]} />
        <path className="loop" d={loop[0]} />
        <path className="arc" d={arcs[0]} />
        {Array.from({ length: n }, (_, k) => see(wild(k / n))).map((q, k) => (
          <circle key={k} className={q[2] < 0 ? "cut behind" : "cut"} cx={CX + R * q[0]} cy={CY - R * q[1]} r={n > 16 ? 3 : 4.5} />
        ))}
        <path className="guide" d={`M${L} ${Y}H${L + W}`} />
        <Grip svg={svg} x={L + (W * turn) / 24} y={Y} now={turn * 15} min={0} max={360} says={`${turn * 15} degrees`} kind="b" label="Turn the sphere" move={(x) => move(((x - L) * 24) / W)} nudge={(d) => move(turn + d)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.2em" } as React.CSSProperties}>
        <p className="big">Largest distance found from the beginning of a piece: {dec(far)}</p>
        <p>{far + 91 / (400 * n) < 1 ? "No piece reaches the point opposite to its beginning. So each piece can be deformed into its arc." : "Some piece moves farther than 1 from its beginning. The distance stays below 2, so here too each piece misses the opposite point. With more pieces one gets the bound 1 that the proof uses."}</p>
      </div>
    </>
  );
}
