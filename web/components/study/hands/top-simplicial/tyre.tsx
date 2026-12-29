"use client";

import type { KeyboardEvent, ReactNode } from "react";
import { corners, paper, town, type Field, type Place } from "./net";
import "./tyre.css";

const [W, H, U] = [520, 420, 62];
/** Where a place of the unrolled map stands in the drawing. */
export const spot = (p: Place): [number, number] => {
  const [x, y] = paper(p);
  return [Math.round((W / 2 + x * U) * 10) / 10, Math.round((H / 2 - y * U) * 10) / 10];
};
export const onMap = (p: Place) => {
  const [x, y] = spot(p);
  return x > 18 && x < W - 18 && y > 18 && y < H - 18;
};
const range = (n: number) => Array.from({ length: 2 * n + 1 }, (_, i) => i - n);
export const PLACES: Place[] = range(4).flatMap((b) => range(7).map((a): Place => [a, b])).filter(onMap);
export const FIELDS: Field[] = range(5).flatMap((b) => range(8).flatMap((a): Field[] => [[a, b, 0], [a, b, 1]])).filter((f) => corners(f).some(onMap));
export const shape = (f: Field) => `M${corners(f).map((p) => spot(p).join(" ")).join("L")}Z`;
/** A road from one place to the next, that leaves room for the numbers. */
export function road(p: Place, q: Place, room = 15) {
  const [[x, y], [z, w]] = [spot(p), spot(q)];
  const t = room / Math.hypot(z - x, w - y);
  return `M${(x + t * (z - x)).toFixed(1)} ${(y + t * (w - y)).toFixed(1)}L${(z - t * (z - x)).toFixed(1)} ${(w - t * (w - y)).toFixed(1)}`;
}
export const press = (go: () => void) => ({
  role: "button",
  tabIndex: 0,
  onClick: go,
  onKeyDown: (e: KeyboardEvent) => {
    if (e.key !== "Enter" && e.key !== " ") return;
    e.preventDefault();
    go();
  },
});

/** The unrolled map of the tyre with seven towns: `land` lies below the roads, the children above the numbers. */
export function Tyre({ start, label, land, children }: { start: number; label: string; land?: ReactNode; children?: ReactNode }) {
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="art art--square tyre" role="group" aria-label={label}>
      {land}
      {FIELDS.map((f) => (
        <path key={f.join()} className="road" d={shape(f)} />
      ))}
      {PLACES.map((p) => {
        const [x, y] = spot(p);
        return (
          <g key={p.join()}>
            <circle className="under" cx={x} cy={y} r={12} />
            <text x={x} y={y + 6.5}>
              {town(start, p)}
            </text>
          </g>
        );
      })}
      {children}
    </svg>
  );
}
