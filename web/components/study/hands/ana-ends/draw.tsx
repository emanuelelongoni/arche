"use client";

import type { CSSProperties, ReactNode, RefObject } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import "./plots.css";

export type Scale = (v: number) => number;
/** Values from a to b become places from A to B of the drawing. */
export const scale =
  (a: number, b: number, A: number, B: number): Scale =>
  (v) =>
    A + ((v - a) * (B - A)) / (b - a);
export const back = (a: number, b: number, A: number, B: number): Scale => scale(A, B, a, b);
export const through = (points: [number, number][]) => `M${points.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L")}`;
/** The graph of f between two places. */
export const graph = (f: (x: number) => number, a: number, b: number, X: Scale, Y: Scale, n = 160) =>
  through(Array.from({ length: n + 1 }, (_, i) => a + ((b - a) * i) / n).map((x) => [X(x), Y(f(x))]));
export const round = (v: number, step: number) => Math.round(Math.round(v / step) * step * 1e6) / 1e6;

/** The sentences beside a drawing. They keep their height while they change. */
export const Say = ({ tall, children }: { tall: string; children: ReactNode }) => (
  <div className="duo__say" aria-live="polite" style={{ "--say": tall } as CSSProperties}>
    {children}
  </div>
);

/** A long number line to pull along, for time and the like. */
export function Pull({ name, says, value, min, max, step, on }: { name: string; says: ReactNode; value: number; min: number; max: number; step: number; on: (v: number) => void }) {
  return (
    <label className="zoom pl-pull">
      <span>{says}</span>
      <input type="range" aria-label={name} min={min} max={max} step={step} value={value} onChange={(e) => on(Number(e.target.value))} />
    </label>
  );
}

/** A point that moves in one direction only: `along` "x" or "y". */
export function One({ svg, along, x, y, v, lo, hi, step, to, kind, label, on }: { svg: RefObject<SVGSVGElement | null>; along: "x" | "y"; x: number; y: number; v: number; lo: number; hi: number; step: number; to: Scale; kind: "a" | "b"; label: string; on: (v: number) => void }) {
  const put = (n: number) => on(clamp(round(n, step), lo, hi));
  return <Grip svg={svg} x={Number(x.toFixed(1))} y={Number(y.toFixed(1))} now={Number(v.toFixed(3))} min={lo} max={hi} kind={kind} label={label} move={(px, py) => put(to(along === "x" ? px : py))} nudge={(d) => put(v + d * step)} />;
}
