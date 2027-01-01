"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { EIGHT, say, times, type Q } from "./quaternion";
import "./portrait.css";

const RINGS: Q[][] = [
  [[1, 0], [1, 1], [-1, 0], [-1, 1]],
  [[1, 2], [1, 3], [-1, 2], [-1, 3]],
];
const MOVES: Q[] = [[1, 1], [1, 2], [1, 3], [-1, 0]];
const spot = (q: Q): [number, number] => {
  const r = RINGS.findIndex((ring) => ring.some((x) => x.join() === q.join()));
  const k = RINGS[r].findIndex((x) => x.join() === q.join());
  const R = r ? 60 : 122;
  const a = (Math.PI / 2) * k + (r ? Math.PI / 4 : 0);
  return [150 + R * Math.sin(a), 150 - R * Math.cos(a)];
};
const n = (v: number) => v.toFixed(1);

/** Multiplication by one element from the left, on the eight elements and on the six cosets. */
export default function FollowMinusOne() {
  const [at, go] = useState(0);
  const g = MOVES[at];
  return (
    <>
      <Choose names={MOVES.map(say)} at={at} on={go} label="Multiply from the left by" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square portrait" role="img" aria-label={`Multiplication by ${say(g)}: ${EIGHT.map((q) => `${say(q)} to ${say(times(g, q))}`).join(", ")}`}>
          {EIGHT.map((q) => {
            const [x, y] = spot(q);
            const [u, v] = spot(times(g, q));
            const l = Math.hypot(u - x, v - y);
            const [dx, dy] = [(u - x) / l, (v - y) / l];
            // the arrows for −1 bend to the left, so that there and back are two lines; the others stay straight and pass no other element
            const bend = g[1] === 0 ? 16 : 0;
            const [cx, cy] = [(x + u) / 2 + dy * bend, (y + v) / 2 - dx * bend];
            const e = Math.hypot(u - cx, v - cy);
            const [ex, ey] = [(u - cx) / e, (v - cy) / e];
            const [tx, ty] = [u - ex * 22, v - ey * 22];
            return (
              <g key={say(q)}>
                <path d={`M${n(x)} ${n(y)}Q${n(cx)} ${n(cy)} ${n(tx)} ${n(ty)}`} className="way" />
                <path d={`M${n(tx + ex * 4)} ${n(ty + ey * 4)}L${n(tx - ex * 7 - ey * 5)} ${n(ty - ey * 7 + ex * 5)}L${n(tx - ex * 7 + ey * 5)} ${n(ty - ey * 7 - ex * 5)}Z`} className="way__tip" />
              </g>
            );
          })}
          {EIGHT.map((q) => {
            const [x, y] = spot(q);
            return (
              <g key={say(q)}>
                <circle cx={n(x)} cy={n(y)} r={18} className="corner" />
                <text x={n(x)} y={n(y + 6)}>
                  {say(q)}
                </text>
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p>
            <b>The eight elements:</b> none stays in its place.
          </p>
          {[1, 2, 3].map((x) => (
            <p key={x}>
              The two cosets of {"{"}±1, ±{"1ijk"[x]}
              {"}"}: {g[1] === 0 || g[1] === x ? "both stay." : "they change places."}
            </p>
          ))}
          {at === 3 && <p>On the six cosets −1 cannot be told from 1.</p>}
        </div>
      </div>
    </>
  );
}
