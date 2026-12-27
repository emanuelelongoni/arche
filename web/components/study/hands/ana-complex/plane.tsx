"use client";

import { useRef, type CSSProperties, type ReactNode, type RefObject } from "react";
import { Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { polar, type Point } from "./loops";
import "./plane.css";

export const ONE = 54;
export const [CX, CY] = [230, 172];
/** The place of a point of the plane in a drawing in which 1 has the length `one`. */
export const at = ([x, y]: Point, one = ONE) => `${(CX + x * one).toFixed(1)} ${(CY - y * one).toFixed(1)}`;
export const through = (w: Point[], one?: number) => `M${w.map((p) => at(p, one)).join("L")}`;

/** With `still`, a picture. Otherwise a group, so that a screen reader finds what can be pulled in it. */
export function Plane({ label, still = false, children }: { label: string; still?: boolean; children: (svg: RefObject<SVGSVGElement | null>) => ReactNode }) {
  const svg = useRef<SVGSVGElement>(null);
  return (
    <svg ref={svg} viewBox="0 0 460 344" className="art art--square" role={still ? "img" : "group"} aria-label={label}>
      {children(svg)}
    </svg>
  );
}
export const complex = ([x, y]: Point, n = 1) => `${dec(x, n)} ${Number(y.toFixed(n)) < 0 ? "−" : "+"} ${dec(Math.abs(y), n)}i`;

/** A point of the plane that can be pulled, in steps, inside a frame or wherever `keep` puts it. With `turn`, a point of a circle round 0: the arrow keys turn it by so many degrees. */
export function Hold({ svg, p, set, step = 0.5, one = ONE, kind = "a", label, reach = 3.8, turn, keep = ([x, y]) => [clamp(x, -3.8, 3.8), clamp(y, -2.8, 2.8)] }: { svg: RefObject<SVGSVGElement | null>; p: Point; set: (p: Point) => void; step?: number; one?: number; kind?: "a" | "b"; label: string; reach?: number; turn?: number; keep?: (p: Point) => Point }) {
  const put = (x: number, y: number) => {
    const q = keep([Math.round(x / step) * step, Math.round(y / step) * step]);
    if (q[0] !== p[0] || q[1] !== p[1]) set(q);
  };
  const same = { svg, x: +(CX + p[0] * one).toFixed(1), y: +(CY - p[1] * one).toFixed(1), kind, label, move: (x: number, y: number) => put((x - CX) / one, (CY - y) / one) };
  if (turn) {
    const degrees = Math.round((Math.atan2(p[1], p[0]) * 180) / Math.PI + 360) % 360;
    return <Grip {...same} now={degrees} bounds={[0, 360 - turn]} says={`${degrees} degrees`} nudge={(d) => set(keep(polar(Math.hypot(p[0], p[1]), (degrees + d * turn) / 360)))} />;
  }
  return <Grip {...same} now={p[0]} bounds={[-reach, reach]} says={complex(p, 2)} nudge={(d, up) => (up ? put(p[0], p[1] + d * step) : put(p[0] + d * step, p[1]))} />;
}
/** Small arrows in the middle of the sides of a way. */
export const Ways = ({ w }: { w: Point[] }) => (
  <>
    {w.map((p, i) => {
      const q = w[(i + 1) % w.length];
      if (Math.hypot(q[0] - p[0], q[1] - p[1]) < 0.6) return null;
      const m: Point = [p[0] * 0.42 + q[0] * 0.58, p[1] * 0.42 + q[1] * 0.58];
      return <path key={i} className="pl-tip" transform={`translate(${at(m)}) rotate(${((Math.atan2(p[1] - q[1], q[0] - p[0]) * 180) / Math.PI).toFixed(1)})`} d="M7 0L-6 6V-6Z" />;
    })}
  </>
);
export const Said = ({ tall, children }: { tall: string; children: ReactNode }) => (
  <div className="duo__say" aria-live="polite" style={{ "--say": tall } as CSSProperties}>
    {children}
  </div>
);
