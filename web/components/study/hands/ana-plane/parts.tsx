"use client";

import { useId, type ReactNode, type RefObject } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { edge, type Four, type Length, type Pair } from "./two";
import "./plane.css";

/** Coordinates of a drawing are rounded, so that server and browser write the same digits. */
export const n1 = (v: number) => Math.round(v * 10) / 10;

/** A piece of the plane: where the point (0, 0) lies in the drawing, and how long 1 is. */
export const plane = (cx: number, cy: number, s: number) => {
  const at = ([x, y]: Pair): Pair => [n1(cx + x * s), n1(cy - y * s)];
  return {
    at,
    back: (px: number, py: number): Pair => [(px - cx) / s, (cy - py) / s],
    path: (ps: Pair[]) => `M${ps.map((p) => at(p).join(" ")).join("L")}`,
    ball: (l: Length, c: Pair = [0, 0], r = 1) => `M${edge(l).map(([x, y]) => at([c[0] + r * x, c[1] + r * y]).join(" ")).join("L")}Z`,
  };
};
export type Plane = ReturnType<typeof plane>;

/** A drawing whose lines are cut off at its edge, while the points that can be taken in hand (`over`) are not. */
export function Board({ w = 460, h = 400, box, label, children, over }: { w?: number; h?: number; box: RefObject<SVGSVGElement | null>; label: string; children: ReactNode; over?: ReactNode }) {
  const id = useId();
  return (
    <svg ref={box} viewBox={`0 0 ${w} ${h}`} className="art art--square" role={over ? "group" : "img"} aria-label={label}>
      <clipPath id={id}>
        <rect width={w} height={h} rx={10} />
      </clipPath>
      <rect width={w} height={h} rx={10} className="pl-sheet" />
      <g clipPath={`url(#${id})`}>{children}</g>
      {over}
    </svg>
  );
}

export const Axes = ({ p, w = 460, h = 400 }: { p: Plane; w?: number; h?: number }) => {
  const [x, y] = p.at([0, 0]);
  return <path className="pl-axes" d={`M0 ${y}H${w}M${x} 0V${h}`} />;
};

/** An arrow from one point of the plane to another. Nothing, if it is too short to be seen. */
export function Arrow({ p, from = [0, 0], to, kind = "a" }: { p: Plane; from?: Pair; to: Pair; kind?: "a" | "b" | "c" }) {
  const [[x, y], [u, v]] = [p.at(from), p.at(to)];
  const l = Math.hypot(u - x, v - y);
  if (l < 3) return null;
  const [dx, dy] = [(u - x) / l, (v - y) / l];
  const k = Math.min(11, l * 0.6);
  const wing = (s: number) => `${n1(u - k * dx - s * k * 0.45 * dy)} ${n1(v - k * dy + s * k * 0.45 * dx)}`;
  return <path className={`pl-arrow pl-arrow--${kind}`} d={`M${x} ${y}L${u} ${v}M${wing(1)}L${u} ${v}L${wing(-1)}`} />;
}

const NAMES = ["first row, first entry", "first row, second entry", "second row, first entry", "second row, second entry"];
/** Four numbers in two rows. */
export function Square({ of, show = (v) => dec(v, 2) }: { of: number[]; show?: (v: number) => ReactNode }) {
  return (
    <span className="pl-mat">
      {of.map((v, i) => (
        <span key={i}>{show(v)}</span>
      ))}
    </span>
  );
}
/** The same, and each of them can be pulled. */
export function OwnSquare({ of, on, min, max, step = 1, show, name }: { of: Four; on: (A: Four) => void; min: number; max: number; step?: number; show?: (v: number) => ReactNode; name: string }) {
  return (
    <span className="pl-mat pl-mat--own">
      {of.map((v, i) => (
        <Scrub key={i} value={v} min={min} max={max} step={step} px={12} label={`${name}: ${NAMES[i]}`} show={show} on={(x) => on(of.map((y, j) => (j === i ? x : y)) as Four)} />
      ))}
    </span>
  );
}
