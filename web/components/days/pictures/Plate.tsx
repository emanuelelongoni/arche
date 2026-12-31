import type { ReactNode } from "react";
import { saidOfWords } from "../../../lib/said";

/** The width that all pictures in the stories are drawn for. On a phone they shrink to about 350, so no lettering below 15. */
export const W = 480;

/** A picture in a story, in the colours of the day. `says` tells it to somebody who can't see it. */
export function Plate({ height, says, caption, children }: { height: number; says: string; caption: ReactNode; children: ReactNode }) {
  return (
    <figure className="plate" data-said={saidOfWords(`${says} ${typeof caption === "string" ? caption : ""}`) || undefined}>
      <svg viewBox={`0 0 ${W} ${height}`} role="img" aria-label={says}>
        {children}
      </svg>
      <figcaption>{caption}</figcaption>
    </figure>
  );
}

const short = (x: number) => +x.toFixed(2);
/** A line through points. */
export const path = (points: number[][], closed = false) => `M${points.map(([x, y]) => `${short(x)} ${short(y)}`).join("L")}${closed ? "Z" : ""}`;

/** An arrow from one point to another, with its head. */
export function Arrow({ from, to, className = "a" }: { from: [number, number]; to: [number, number]; className?: string }) {
  const turn = Math.atan2(to[1] - from[1], to[0] - from[0]);
  const wing = (by: number) => [to[0] - 9 * Math.cos(turn + by), to[1] - 9 * Math.sin(turn + by)];
  return <path className={className} d={`${path([from, to])}${path([wing(0.45), to, wing(-0.45)])}`} />;
}

/** The part of a disc between two directions, in degrees, counted against the clock from the right. */
export function wedge(x: number, y: number, r: number, from: number, to: number) {
  const at = (d: number) => `${short(x + r * Math.cos((d * Math.PI) / 180))} ${short(y - r * Math.sin((d * Math.PI) / 180))}`;
  return `M${short(x)} ${short(y)}L${at(from)}A${r} ${r} 0 ${to - from > 180 ? 1 : 0} 0 ${at(to)}Z`;
}
