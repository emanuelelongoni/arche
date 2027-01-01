"use client";

import { useRef, type PointerEvent } from "react";
import { place } from "../kit";
import { clamp } from "../numbers";
import "./layers.css";

export interface Row {
  names: string[];
  /** a: green, b: orange, ab: both, new: a warm mark, off: hollow, blue and gold: painted. */
  tone?: (i: number) => "a" | "b" | "ab" | "new" | "off" | "blue" | "gold" | undefined;
  /** Written at the left edge, beside the row. */
  title?: string;
  /** What a press does, by finger or with the Enter key. */
  press?: (i: number) => void;
  /** What the point is, for those who do not see the drawing. */
  says?: (i: number) => string;
}
export interface Step {
  /** Where the points of this row go in the next one; -1 for nowhere. */
  f: number[];
  on?: (i: number) => boolean;
  /** Draw it from below to above. */
  back?: boolean;
}

/**
 * Rows of points with the arrows of maps between them, from above to below. A point can be pulled sideways, to where its arrow shall go
 * (`send`, for one row), and pressed. An instrument for every tool that shows a map between small sets.
 */
export function Layers({ rows, steps, send, pull = 0, goal = pull + 1, pitch = 104, drop = 170, left = 0, label }: { rows: Row[]; steps: Step[]; send?: (i: number, y: number) => void; pull?: number; goal?: number; pitch?: number; drop?: number; left?: number; label: string }) {
  const svg = useRef<SVGSVGElement>(null);
  const held = useRef<{ x: number; y: number; moved: boolean } | null>(null);
  const W = 600;
  const x = (r: number, i: number) => left + (W - left) / 2 + (i - (rows[r].names.length - 1) / 2) * pitch;
  const y = (r: number) => 46 + r * drop;
  const last = rows.length - 1;
  return (
    <svg ref={svg} viewBox={`0 0 ${W} ${y(last) + 56}`} className="art layers" role="group" aria-label={label}>
      {steps.flatMap(({ f, on, back }, r) =>
        f.map((v, i) => {
          if (v < 0) return null;
          // The heads that arrive at one point stand side by side.
          const same = f.filter((u) => u === v).length;
          const beside = (f.slice(0, i).filter((u) => u === v).length - (same - 1) / 2) * 13;
          const [x0, dx, dy] = [x(r, i), x(r + 1, v) + beside - x(r, i), drop - 34];
          const l = Math.hypot(dx, dy);
          const at = (d: number, side: number) => `${x0 + (dx * d) / l + (dy * side) / l} ${y(r) + 17 + (dy * d) / l - (dx * side) / l}`;
          return <path key={`${r},${i}`} className="edge" data-on={on?.(i) || undefined} d={`M${at(0, 0)}L${at(l, 0)}${back ? `M${at(9, 5)}L${at(0, 0)}L${at(9, -5)}` : `M${at(l - 9, 5)}L${at(l, 0)}L${at(l - 9, -5)}`}`} />;
        }),
      )}
      {rows.map((row, r) => (
        <g key={r}>
          {row.title && (
            <text x={0} y={y(r) + 6} className="row">
              {row.title}
            </text>
          )}
          {row.names.map((name, i) => {
            const pulls = send && r === pull;
            const { press } = row;
            const to = (e: PointerEvent) => {
              const h = held.current;
              if (!h) return;
              if (Math.hypot(e.clientX - h.x, e.clientY - h.y) > 6) h.moved = true;
              if (h.moved && pulls) send(i, clamp(Math.round((place(svg.current!, e).x - x(goal, 0)) / pitch), 0, rows[goal].names.length - 1));
            };
            return (
              <g
                key={i}
                className="point"
                data-tone={row.tone?.(i)}
                data-pull={pulls || undefined}
                transform={`translate(${x(r, i)} ${y(r)})`}
                {...(pulls || press
                  ? {
                      role: "button",
                      tabIndex: 0,
                      "aria-label": row.says?.(i) ?? name,
                      onPointerDown: (e) => {
                        held.current = { x: e.clientX, y: e.clientY, moved: false };
                        e.currentTarget.setPointerCapture(e.pointerId);
                      },
                      onPointerMove: to,
                      onPointerUp: () => {
                        if (held.current && !held.current.moved) press?.(i);
                        held.current = null;
                      },
                      onPointerCancel: () => (held.current = null),
                      onKeyDown: (e) => {
                        const d = { ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1 }[e.key];
                        if (d && pulls) send(i, clamp((steps[pull].f[i] ?? 0) + d, 0, rows[goal].names.length - 1));
                        else if (press && (e.key === "Enter" || e.key === " ")) press(i);
                        else return;
                        e.preventDefault();
                      },
                    }
                  : {})}
              >
                <circle r={24} className="hit" />
                <circle r={10} className="spot" />
                <text x={r && r < last ? 18 : 0} y={r === last && r ? 38 : r ? 6 : -20} className="cap" style={r && r < last ? { textAnchor: "start" } : undefined}>
                  {name}
                </text>
              </g>
            );
          })}
        </g>
      ))}
    </svg>
  );
}
