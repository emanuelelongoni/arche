"use client";

import { useRef, type ReactNode } from "react";
import { Grip } from "../kit";
import { clamp, dec } from "../numbers";
import type { P } from "./small";

export const [W, H] = [440, 400];
/** From the plane to the drawing, with s units of the drawing for the length 1 and the point `mid` in its middle. */
export const view = (s: number, mid: P = [0, 0]) => ({
  s,
  mid,
  x: (p: P) => W / 2 + (p[0] - mid[0]) * s,
  y: (p: P) => H / 2 - (p[1] - mid[1]) * s,
  d(points: readonly P[], closed = true) {
    return points.length ? "M" + points.map((p) => `${this.x(p).toFixed(1)} ${this.y(p).toFixed(1)}`).join("L") + (closed ? "Z" : "") : "";
  },
  /** The line of the points x with u·x = c, as long as the drawing. */
  line(u: P, c: number) {
    const n = u[0] ** 2 + u[1] ** 2;
    const f: P = [(u[0] * c) / n, (u[1] * c) / n];
    const k = 1200 / s / Math.sqrt(n);
    return this.d([[f[0] - k * u[1], f[1] + k * u[0]], [f[0] + k * u[1], f[1] - k * u[0]]], false);
  },
});
export type View = ReturnType<typeof view>;
export const LETTERS = "abcdefghi";

/** A drawing with points that the reader moves, in steps of `step`. `marks`: what stands beside the points, if it is not their names. `digits`: the decimals that are read out, if `move` puts the points between the steps. `reach`: how far the points go to each side from the middle, if this is less than the drawing. */
export function Field({ v, points, move, names = LETTERS, marks, step = 1, digits = Number.isInteger(step) ? 0 : Number.isInteger(10 * step) ? 1 : 2, kinds, reach, says, children, over }: { v: View; points: readonly P[]; move: (i: number, p: P) => void; names?: string; marks?: readonly string[]; step?: number; digits?: number; kinds?: ("a" | "b")[]; reach?: P; says: string; children?: ReactNode; over?: ReactNode }) {
  const svg = useRef<SVGSVGElement>(null);
  const [rx, ry] = reach ?? [(W / 2 - 16) / v.s, (H / 2 - 16) / v.s].map((r) => Math.floor(r / step) * step);
  const put = (i: number, x: number, y: number) => {
    const snap = (a: number, m: number, r: number) => Number(clamp(Math.round(a / step) * step, m - r, m + r).toFixed(3));
    const p: P = [snap(x, v.mid[0], rx), snap(y, v.mid[1], ry)];
    if (p[0] !== points[i][0] || p[1] !== points[i][1]) move(i, p);
  };
  /** One step with the keys changes one coordinate only, so a point between the grid lines comes back when the reader goes back. */
  const nudged = (i: number, k: 0 | 1, e: number) => {
    const [now, r] = [points[i][k], [rx, ry][k]];
    const next = Number(clamp(now + e * step, v.mid[k] - r, v.mid[k] + r).toFixed(12));
    if (next !== now) move(i, k ? [points[i][0], next] : [next, points[i][1]]);
  };
  return (
    <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label={says}>
      <svg x={0} y={0} width={W} height={H} viewBox={`0 0 ${W} ${H}`} aria-hidden="true">
        {children}
      </svg>
      {points.map((p, i) => (
        <Grip
          key={i}
          svg={svg}
          x={v.x(p)}
          y={v.y(p)}
          now={p[0]}
          min={v.mid[0] - rx}
          max={v.mid[0] + rx}
          says={`${dec(p[0], digits)}, ${dec(p[1], digits)}`}
          kind={kinds?.[i] ?? "a"}
          label={`The point ${names[i]}`}
          move={(x, y) => put(i, v.mid[0] + (x - W / 2) / v.s, v.mid[1] + (H / 2 - y) / v.s)}
          nudge={(e, up) => nudged(i, up ? 1 : 0, e)}
        />
      ))}
      <g aria-hidden="true">
        {points.map((p, i) => (
          <text key={i} className="mark" x={v.x(p) + 13} y={v.y(p) - 11}>
            {marks ? marks[i] : names[i]}
          </text>
        ))}
        {over}
      </g>
    </svg>
  );
}
