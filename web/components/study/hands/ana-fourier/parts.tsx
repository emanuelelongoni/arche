"use client";

import { useRef, type CSSProperties, type ReactNode } from "react";
import { Choose, Grip, place } from "../kit";
import { clamp, dec } from "../numbers";
import { NODES, type Heights } from "./waves";
import "./waves.css";

export const W = 460;
const L = 14;
const SPAN = W - 2 * L;
/** The place of x between 0 and 1, and of a height, in a drawing whose middle line is at `mid`. */
export const px = (x: number) => +(L + x * SPAN).toFixed(2);
export const py = (y: number, mid = 130, one = 88) => +(mid - y * one).toFixed(2);
const GRID = Array.from({ length: 241 }, (_, i) => i / 240);
export const path = (f: (x: number) => number, mid?: number, one?: number, more: number[] = []) => `M${[...GRID, ...more].sort((a, b) => a - b).map((x) => `${px(x)} ${py(clamp(f(x), -9, 9), mid, one)}`).join("L")}`;
/** The reader's function itself: straight lines between its heights. */
export const drawn = (h: Heights, one?: number) => `M${h.map((v, j) => `${px(j / NODES)} ${py(v, 130, one)}`).join("L")}`;

const round = (v: number) => clamp(Math.round(v * 10) / 10, -1, 1);
/** One height changed. The two ends of the round are one place, unless the function may jump there. */
export const change = (h: Heights, j: number, v: number, jumps = false): Heights => h.map((o, i) => (i === j || (!jumps && i % NODES === j % NODES) ? round(v) : o));

/** A drawing in which the heights can be pulled: anywhere above or below a mark, or with the arrow keys. */
export function Pull({ h, set, jumps = false, free = () => true, height = 260, one = 88, label, children }: { h: Heights; set: (h: Heights) => void; jumps?: boolean; free?: (j: number) => boolean; height?: number; one?: number; label: string; children?: ReactNode }) {
  const svg = useRef<SVGSVGElement>(null);
  const held = useRef<number | null>(null);
  const to = (j: number, y: number) => set(change(h, j, (130 - y) / one, jumps));
  return (
    <svg ref={svg} viewBox={`0 0 ${W} ${height}`} className="art art--square" role="group" aria-label={label}>
      <rect
        className="wv-field"
        x={0}
        y={10}
        width={W}
        height={240}
        onPointerDown={(e) => {
          const p = place(svg.current!, e);
          const j = clamp(Math.round(((p.x - L) / SPAN) * NODES), 0, NODES);
          if (!free(j)) return;
          held.current = j;
          e.currentTarget.setPointerCapture(e.pointerId);
          to(j, p.y);
        }}
        onPointerMove={(e) => held.current !== null && to(held.current, place(svg.current!, e).y)}
        onPointerUp={() => (held.current = null)}
        onPointerCancel={() => (held.current = null)}
      />
      <path className="axis" d={`M${L} 130H${W - L}`} />
      {children}
      {h.map((v, j) => free(j) && <Grip key={j} svg={svg} x={px(j / NODES)} y={py(v, 130, one)} now={v} min={-1} max={1} says={dec(v, 1)} kind="a" label={`Height at ${j} twelfths`} move={(_, y) => to(j, y)} nudge={(d) => set(change(h, j, v + d / 10, jumps))} />)}
    </svg>
  );
}

export type Given = { name: string; h: Heights };
export const Begin = ({ given, h, set }: { given: Given[]; h: Heights; set: (h: Heights) => void }) => <Choose names={given.map((g) => g.name)} at={given.findIndex((g) => g.h.every((v, j) => v === h[j]))} on={(i) => set(given[i].h)} label="A function to begin with" />;

export const Say = ({ tall, children }: { tall: string; children: ReactNode }) => (
  <div className="duo__say" aria-live="polite" style={{ "--say": tall } as CSSProperties}>
    {children}
  </div>
);

export const HILL: Given = { name: "a hill", h: [-0.6, -0.6, -0.6, -0.4, 0.2, 0.8, 1, 0.8, 0.2, -0.4, -0.6, -0.6, -0.6] };
export const ROUGH: Given = { name: "a rough one", h: [0.2, 0.9, -0.3, 0.6, -0.8, 0.1, 0.7, -0.5, 0.4, -0.9, -0.2, 0.8, 0.2] };
export const STEEP: Given = { name: "two levels", h: [-0.8, -0.8, -0.8, 0.8, 0.8, 0.8, 0.8, 0.8, 0.8, -0.8, -0.8, -0.8, -0.8] };
export const FLAT: Given = { name: "a constant", h: Array(13).fill(0.5) };
/** Waves with an odd number of crests only: the second half of the round is the first with the other sign. */
export const TURNED: Given = { name: "up as down", h: [0, 0.6, 1, 0.8, 0.8, 0.4, 0, -0.6, -1, -0.8, -0.8, -0.4, 0] };
