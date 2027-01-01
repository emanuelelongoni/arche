"use client";

import type { KeyboardEvent, ReactNode } from "react";
import { type Perm, type Ring, cycles, laid, on, round } from "./perm";
import "./rings.css";

/** A place of a drawing that can be pressed. */
export function Tap({ x, y, r = 27, label, pressed, on, children }: { x: number; y: number; r?: number; label: string; pressed?: boolean; on: () => void; children: ReactNode }) {
  return (
    <g
      className="tap"
      transform={`translate(${x} ${y})`}
      role="button"
      tabIndex={0}
      aria-label={label}
      aria-pressed={pressed}
      onClick={on}
      onKeyDown={(e: KeyboardEvent) => {
        if (e.key !== "Enter" && e.key !== " ") return;
        e.preventDefault();
        on();
      }}
    >
      <circle r={r} className="hit" />
      {children}
    </g>
  );
}

/** The arrows of one ring, from each point to the next. `gap` is what is left free at each point. */
export function ringWay(g: Ring, free: number, head: number): string {
  const n = g.points.length;
  if (n < 2) return "";
  const cut = 2 * Math.asin(Math.min(0.95, free / (2 * g.r)));
  const at = (t: number, r = g.r) => `${round(g.x + r * Math.cos(t))} ${round(g.y + r * Math.sin(t))}`;
  return g.points
    .map((_, i) => {
      const [a, b] = [(2 * Math.PI * i) / n - Math.PI / 2 + cut, (2 * Math.PI * (i + 1)) / n - Math.PI / 2 - cut];
      const back = head / g.r;
      const wide = head * 0.62;
      const tip = head ? `M${at(b - back, g.r - wide)}L${at(b)}L${at(b - back, g.r + wide)}` : "";
      return `M${at(a)}A${round(g.r)} ${round(g.r)} 0 0 1 ${at(b)}${tip}`;
    })
    .join("");
}

/** A permutation as its journeys: one ring for each cycle. */
export function Rings({ p, W = 460, H = 230, gap = 60, names, look, press, label, inner }: { p: Perm; W?: number; H?: number; gap?: number; names?: (x: number) => ReactNode; look?: (x: number) => string; press?: (x: number) => void; label?: string; inner?: (g: Ring) => ReactNode }) {
  const { rings, k } = laid(cycles(p), W, H, gap, gap * 0.43);
  const spot = 17 * (gap / 60) * k;
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="art art--square rings" role={press ? "group" : "img"} aria-label={label ?? "The cycles, drawn as circles"}>
      {rings.map((g) => (
        <g key={g.points[0]}>
          <path className="pway" d={ringWay(g, spot * 1.25, spot * 0.55)} />
          {inner?.(g)}
          {g.points.map((x, i) => {
            const [px, py] = on(g, i);
            const dot = (
              <>
                <circle r={round(spot)} className={`spot ${g.points.length < 2 ? "spot--stays" : ""} ${look?.(x) ?? ""}`} />
                <text y={7}>{names ? names(x) : x}</text>
              </>
            );
            return press ? (
              <Tap key={x} x={px} y={py} r={round(spot * 1.6)} label={`Point ${names ? names(x) : x}`} on={() => press(x)}>
                {dot}
              </Tap>
            ) : (
              <g key={x} transform={`translate(${px} ${py})`}>
                {dot}
              </g>
            );
          })}
        </g>
      ))}
    </svg>
  );
}

/** An exponent in a sentence. */
export const Up = ({ children }: { children: ReactNode }) => <sup style={{ fontSize: "0.7em", lineHeight: 0 }}>{children}</sup>;

/** Cycles in a sentence: each stays on one line. */
export function Written({ p, first = 0, fixed = false }: { p: Perm; first?: number; fixed?: boolean }) {
  const cs = cycles(p).filter((c) => fixed || c.length > 1);
  return cs.length ? (
    <>
      {cs.map((c) => (
        <span key={c[0]} className="cyc">
          ({c.map((x) => x + first).join("\u2009\u00a0")})
        </span>
      ))}
    </>
  ) : (
    <>e</>
  );
}
export const list = (o: (string | number)[]) => (o.length < 2 ? `${o[0] ?? ""}` : `${o.slice(0, -1).join(", ")} and ${o.at(-1)}`);
export const count = (n: number, one: string, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;
