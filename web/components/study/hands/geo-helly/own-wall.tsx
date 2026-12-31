"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { H, W, view } from "./field";
import type { P } from "./small";
import "./helly.css";

/** A convex set as the hull of points and of discs of one radius around them. */
const SETS: { name: string; at: P[]; r: number }[] = [
  { name: "two coins and a band", at: [[-1.4, 0], [1.4, 0]], r: 1.3 },
  { name: "a square", at: [[-1.6, -1.6], [1.6, -1.6], [1.6, 1.6], [-1.6, 1.6]], r: 0 },
  { name: "a stone", at: [[-1.7, -1], [1.7, -1], [0, 1.4]], r: 0.7 },
  { name: "a coin", at: [[0, 0]], r: 2 },
];
const v = view(58);

/** A wall is pushed towards a convex set from a direction that the reader chooses. Where does it touch? */
export default function OwnWall() {
  const [k, pick] = useState(0);
  const [deg, turn] = useState(70);
  const { at, r } = SETS[k];
  const a = (deg * Math.PI) / 180;
  const u: P = [Math.cos(a), Math.sin(a)];
  const height = (p: P) => p[0] * u[0] + p[1] * u[1];
  const top = Math.max(...at.map(height));
  const touch = at.filter((p) => height(p) > top - 1e-9).map((p): P => [p[0] + r * u[0], p[1] + r * u[1]]);
  const [n] = [at.length];
  /** The edge of the set: the sides pushed out by r, and arcs between them. */
  const side = at.map((p, i) => {
    const q = at[(i + 1) % n];
    const l = Math.hypot(q[0] - p[0], q[1] - p[1]) || 1;
    const o: P = [((q[1] - p[1]) / l) * r, (-(q[0] - p[0]) / l) * r];
    return [[p[0] + o[0], p[1] + o[1]], [q[0] + o[0], q[1] + o[1]]] as [P, P];
  });
  const put = (p: P) => `${v.x(p).toFixed(1)} ${v.y(p).toFixed(1)}`;
  const R = r * v.s;
  const d = n === 1 ? `M${put([r, 0])}A${R} ${R} 0 1 0 ${put([-r, 0])}A${R} ${R} 0 1 0 ${put([r, 0])}Z` : `M${put(side[0][0])}` + side.map(([, q], i) => `L${put(q)}A${R} ${R} 0 0 0 ${put(side[(i + 1) % n][0])}`).join("") + "Z";
  return (
    <>
      <p>Turn the wall. It always touches the shape, and the whole shape is behind it.</p>
      <Choose names={SETS.map((s) => s.name)} at={k} on={pick} label="The convex set" />
      <label className="dial">
        The direction of the wall
        <input type="range" min={0} max={360} step={5} value={deg} aria-valuetext={`${deg} degrees`} onChange={(e) => turn(Number(e.target.value))} />
      </label>
      <div className="duo duo--even">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label={touch.length > 1 ? "The wall touches a whole segment" : "The wall touches one point"}>
          <svg x={0} y={0} width={W} height={H} viewBox={`0 0 ${W} ${H}`}>
            <path className="body" d={d} />
            <path className="rim" d={d} />
            <path className="rim rim--warm" d={v.line(u, top + r)} />
            {touch.length > 1 && <path className="hop hop-a" strokeWidth={5} d={v.d(touch, false)} />}
            {touch.map((p, i) => (
              <circle key={i} className="crumb" cx={v.x(p)} cy={v.y(p)} r={7} />
            ))}
          </svg>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as CSSProperties}>
          {touch.length > 1 ? (
            <>
              <p className="big">It touches a whole segment.</p>
              <p>The two ends are corners. {r ? "But each of them lies on no other wall: turn a little, and another point is touched." : "Turn a little, and one of them alone is touched."}</p>
            </>
          ) : (
            <>
              <p className="big">It touches in one point.</p>
              <p>This is a corner, near ({dec(touch[0][0], 1)}, {dec(touch[0][1], 1)}). {r ? `On one arc the point moves when you turn.${n > 2 ? " But each step is five degrees, and this can jump over a straight side to the next arc." : ""}` : "It stays the same one until a whole side is touched."}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
