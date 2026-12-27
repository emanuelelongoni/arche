"use client";

import { useRef } from "react";
import { Grip } from "../kit";
import { edge } from "./polynomials";
import "../ring-circle/circle.css";

const [X0, WIDE, FLOOR, UP] = [46, 340, 250, 42];
/** The highest height that can be drawn. Above it there is a place for "no coefficient". */
export const TOP = 4;
const y = (h: number | null) => FLOOR - (h ?? TOP + 1) * UP;

/** Heights over the places 0 to n, and the line from the first to the last. With `on` the points can be pulled; null is the coefficient 0. */
export function Heights({ h, on }: { h: (number | null)[]; on?: (i: number, to: number | null) => void }) {
  const svg = useRef<SVGSVGElement>(null);
  const n = h.length - 1;
  const x = (i: number) => X0 + (i * WIDE) / n;
  const { below, whole } = edge(h);
  const put = (i: number, v: number) => on!(i, v > TOP && i > 0 && i < n ? null : Math.max(0, Math.min(TOP, v)));
  return (
    <svg ref={svg} viewBox={`0 0 ${2 * X0 + WIDE} 290`} className="art art--square" role={on ? "group" : "img"} aria-label={`Heights: ${h.map((v, i) => `${v === null ? "none" : v} over ${i}`).join(", ")}`}>
      {Array.from({ length: TOP + 1 }, (_, v) => (
        <g key={v}>
          <path d={`M${X0 - 14} ${y(v)}H${x(n) + 14}`} className="axis" style={{ opacity: 0.45 }} />
          <text x={14} y={y(v) + 5} className="num--pale">
            {v}
          </text>
        </g>
      ))}
      {h.map((_, i) => (
        <text key={i} x={x(i)} y={FLOOR + 30} className="num--pale">
          {i}
        </text>
      ))}
      <path d={`M${x(0)} ${y(h[0])}L${x(n)} ${y(h[n])}`} className="chord-a" style={{ strokeWidth: 3 }} />
      {whole
        .filter((i) => i > 0 && i < n)
        .map((i) => (
          <circle key={i} cx={x(i)} cy={y(h[0]! + ((h[n]! - h[0]!) * i) / n)} r={15} className="goal" />
        ))}
      {h.map((v, i) =>
        on ? (
          <Grip key={i} svg={svg} x={x(i)} y={y(v)} now={v ?? TOP + 1} min={0} max={i > 0 && i < n ? TOP + 1 : TOP} says={v === null ? "the coefficient is 0" : `height ${v}`} kind={v === null || below.includes(i) ? "b" : "a"} label={`Height over ${i}`} move={(_, py) => put(i, Math.round((FLOOR - py) / UP))} nudge={(d) => put(i, (v ?? TOP + 1) + d)} />
        ) : (
          v !== null && <circle key={i} cx={x(i)} cy={y(v)} r={8} className={below.includes(i) ? "dot-b" : "bar"} />
        ),
      )}
      {on && n > 1 && (
        <text x={(x(1) + x(n - 1)) / 2} y={18} className="num--pale">
          here the coefficient is 0
        </text>
      )}
    </svg>
  );
}
