"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { H, W, view } from "../geo-helly/field";
import { joints, PLANES, type Q } from "./space";
import "../geo-helly/helly.css";
import "./incidence.css";

const COUNT = [3, 4, 5, 6];

/** Planes in space, the lines in which they meet, and the joints. The reader turns it. */
export default function OwnPlanes() {
  const [k, set] = useState(5);
  const [w, turn] = useState(20);
  const { lines, points } = joints(PLANES.slice(0, k));
  const [c, s, t, u] = [Math.cos((w * Math.PI) / 180), Math.sin((w * Math.PI) / 180), Math.cos(0.42), Math.sin(0.42)];
  // The middle of the joints stays in the middle of the drawing, and the farthest one fits into it.
  const m = [0, 1, 2].map((i) => (Math.min(...points.map((q) => q[i])) + Math.max(...points.map((q) => q[i]))) / 2);
  const far = Math.max(1.2, ...points.map((q) => Math.hypot(...q.map((x, i) => x - m[i]))));
  const v = view(170 / far);
  const flat = (q: Q) => {
    const [x, y, z] = q.map((a, i) => a - m[i]);
    return [c * x - s * y, t * z + u * (s * x + c * y)] as const;
  };
  /** A line as far as its joints reach, and a little farther. */
  const drawn = lines.map(({ p, d, on }) => {
    const r = on.length ? [Math.min(...on) - far / 5, Math.max(...on) + far / 5] : [];
    return v.d(r.map((x) => flat([p[0] + x * d[0], p[1] + x * d[1], p[2] + x * d[2]])), false);
  });
  return (
    <>
      <p>How many planes?</p>
      <Choose names={COUNT} at={COUNT.indexOf(k)} on={(i) => set(COUNT[i])} label="How many planes" />
      <div className="dial">
        <label htmlFor="turn-planes">Turn it</label>
        <input id="turn-planes" type="range" min={0} max={360} step={2} value={w} onChange={(e) => turn(Number(e.target.value))} />
      </div>
      <div className="duo duo--even">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label={`${lines.length} lines with ${points.length} joints`}>
          <svg x={0} y={0} width={W} height={H} viewBox={`0 0 ${W} ${H}`}>
            <path className="edge" d={drawn.join("")} />
            {points.map((q, i) => (
              <circle key={i} className="crumb" cx={v.x(flat(q))} cy={v.y(flat(q))} r={6} />
            ))}
          </svg>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as CSSProperties}>
          <p className="big">
            {lines.length} lines, {points.length} {points.length === 1 ? "joint" : "joints"}.
          </p>
          <p>Each line belongs to two of the planes. The other {k - 2 === 1 ? "one cuts" : `${k - 2} cut`} it in {k - 2 === 1 ? "one joint" : `${k - 2} joints`}.</p>
          <p>In the drawing lines may seem to cross elsewhere. Turn it, and see that they do not meet in space.</p>
        </div>
      </div>
    </>
  );
}
