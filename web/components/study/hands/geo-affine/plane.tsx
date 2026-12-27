"use client";

import { useId, useRef, type ReactNode, type RefObject } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import { Frac } from "../nt-division/parts";
import { q, num, type Pt, type Q } from "./exact";
import "./plane.css";

export const two = (v: number) => Number(v.toFixed(2));
/** The part of a plane that a drawing shows: x from x0, y from y0 upwards, so many units wide and high, `u` to a unit. */
export type View = { x0: number; y0: number; w: number; h: number; u: number };
export const X = (v: View, x: number) => two((x - v.x0) * v.u);
export const Y = (v: View, y: number) => two((v.y0 + v.h - y) * v.u);
const path = (v: View, p: Pt[]) => "M" + p.map(([x, y]) => `${X(v, x)} ${Y(v, y)}`).join("L");

type Is = "other" | "pale" | "dash" | "goal";
/** A drawing of a part of a plane. What it holds is cut off at its border; `over`, with the points to pull, is not. */
export function Plane({ view, label, grid = true, axes, children, over, square = true }: { view: View; label: string; grid?: boolean; axes?: boolean; children?: ReactNode; over?: (svg: RefObject<SVGSVGElement | null>) => ReactNode; square?: boolean }) {
  const svg = useRef<SVGSVGElement>(null);
  const id = useId();
  const [w, h] = [view.w * view.u, view.h * view.u];
  const from = (a: number, n: number) => Array.from({ length: Math.floor(a + n) - Math.ceil(a) + 1 }, (_, i) => Math.ceil(a) + i);
  return (
    <svg ref={svg} viewBox={`0 0 ${w} ${h}`} className={square ? "art art--square" : "art"} role={over ? "group" : "img"} aria-label={label}>
      <defs>
        <clipPath id={id}>
          <rect width={w} height={h} />
        </clipPath>
      </defs>
      <g clipPath={`url(#${id})`}>
        {grid && from(view.x0, view.w).flatMap((x) => from(view.y0, view.h).map((y) => <circle key={`${x} ${y}`} cx={X(view, x)} cy={Y(view, y)} r={1.6} className="geo-grid" />))}
        {axes && <path className="axis" d={`M0 ${Y(view, 0)}H${w}M${X(view, 0)} 0V${h}`} />}
        {children}
      </g>
      {over?.(svg)}
    </svg>
  );
}
/** Pieces between points; closed and filled if `fill`. */
export const Path = ({ view, p, is, fill }: { view: View; p: Pt[]; is?: Is; fill?: boolean }) => <path className={fill ? "geo-fill" : "geo-line"} data-is={is} d={path(view, p) + (fill ? "Z" : "")} />;
/** The whole line through two different points. */
export function Line({ view, a, b, is }: { view: View; a: Pt; b: Pt; is?: Is }) {
  const [dx, dy] = [b[0] - a[0], b[1] - a[1]];
  const l = Math.hypot(dx, dy);
  if (!l) return null;
  const s = (4 * (view.w + view.h) + Math.abs(a[0]) + Math.abs(a[1])) / l;
  return <Path view={view} is={is} p={[[a[0] - s * dx, a[1] - s * dy], [a[0] + s * dx, a[1] + s * dy]]} />;
}
/** A shift from one point to another. */
export function Arrow({ view, a, b, is }: { view: View; a: Pt; b: Pt; is?: Is }) {
  const [x, y] = [(b[0] - a[0]) * view.u, (a[1] - b[1]) * view.u];
  const l = Math.hypot(x, y);
  if (l < 1) return null;
  const [ex, ey] = [x / l, y / l];
  const [X2, Y2] = [X(view, b[0]), Y(view, b[1])];
  const at = (back: number, side: number) => `${two(X2 - back * ex - side * ey)} ${two(Y2 - back * ey + side * ex)}`;
  return (
    <g>
      <path className="geo-line" data-is={is} d={`M${X(view, a[0])} ${Y(view, a[1])}L${at(Math.min(9, l / 2), 0)}`} />
      <path className="geo-tip" data-is={is} d={`M${at(0, 0)}L${at(13, 5.5)}L${at(13, -5.5)}Z`} />
    </g>
  );
}
export const Dot = ({ view, p, open, r = 6 }: { view: View; p: Pt; open?: boolean; r?: number }) => <circle cx={X(view, p[0])} cy={Y(view, p[1])} r={r} className={open ? "geo-open" : "geo-point"} />;
/** A name beside a point, by default above it on the right. */
export const Name = ({ view, p, dx = 16, dy = -13, children }: { view: View; p: Pt; dx?: number; dy?: number; children: ReactNode }) => (
  <text className="geo-name" x={two(X(view, p[0]) + dx)} y={two(Y(view, p[1]) + dy)}>
    {children}
  </text>
);
/** A point to pull, in steps, inside the drawing. `on` gets the nearest place that is allowed; `min` and `max` bound the first coordinate if `on` allows less than the drawing. */
export function Pull({ svg, view, p, step = 1, label, says, kind = "a", edge = 0.4, min, max, on }: { svg: RefObject<SVGSVGElement | null>; view: View; p: Pt; step?: number; label: string; says?: string; kind?: "a" | "b"; edge?: number; min?: number; max?: number; on: (p: Pt) => void }) {
  const lim = (v: number, lo: number, n: number) => clamp(Math.round(v / step) * step, Math.ceil((lo + edge) / step) * step, Math.floor((lo + n - edge) / step) * step);
  const [first, last] = [lim(-Infinity, view.x0, view.w), lim(Infinity, view.x0, view.w)];
  const put = (x: number, y: number) => {
    const n: Pt = [lim(x, view.x0, view.w), lim(y, view.y0, view.h)];
    if (n[0] !== p[0] || n[1] !== p[1]) on(n);
  };
  return <Grip svg={svg} x={X(view, p[0])} y={Y(view, p[1])} now={p[0]} min={min ?? first} max={max ?? last} says={says ?? `${p[0]}, ${p[1]}`} kind={kind} label={label} move={(x, y) => put(view.x0 + x / view.u, view.y0 + view.h - y / view.u)} nudge={(d, upright) => (upright ? put(p[0], p[1] + d * step) : put(p[0] + d * step, p[1]))} />;
}

/** A fraction with its sign; very long ones as a decimal number. */
export function Rat({ v }: { v: Q }) {
  const n = v.n < 0n ? -v.n : v.n;
  return (
    <span style={{ whiteSpace: "nowrap" }}>
      {v.n < 0n && "−"}
      {v.d === 1n ? String(n) : v.d > 9999n ? `about ${Math.abs(num(v)).toFixed(2)}` : <Frac a={String(n)} b={String(v.d)} />}
    </span>
  );
}
/** A number in steps of a half, a quarter, … as a fraction. */
export const rat = (v: number, of = 4) => <Rat v={q(Math.round(v * of), of)} />;
export const Point = ({ x, y }: { x: ReactNode; y: ReactNode }) => (
  <span style={{ whiteSpace: "nowrap" }}>
    ({x}, {y})
  </span>
);
export const nums = (p: [Q, Q]): Pt => [num(p[0]), num(p[1])];

/** The names of the points that lie outside the drawing, as a sentence, or null. */
export function outside(view: View, points: { name: string; p: Pt }[]): string | null {
  const far = points.filter(({ p }) => p[0] < view.x0 || p[0] > view.x0 + view.w || p[1] < view.y0 || p[1] > view.y0 + view.h).map((x) => x.name);
  if (!far.length) return null;
  const last = far.pop();
  return far.length ? `${far.join(", ")} and ${last} lie outside the drawing.` : `${last} lies outside the drawing.`;
}
