"use client";

import { useRef, type KeyboardEvent, type PointerEvent, type ReactNode } from "react";
import { place } from "../kit";
import { clamp } from "../numbers";
import { seen, unseen, unit, type Vec, type View } from "./sphere";
import "./balls.css";

const R = 58; // the radius of a ball; the outer centres lie two radii from the middle
const n = (v: number) => v.toFixed(1);
const KEYS: Record<string, [number, number]> = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1] };
/** Arrow keys as steps right and up. */
const keys = (step: (x: number, y: number) => void) => (e: KeyboardEvent) => {
  const k = KEYS[e.key];
  if (!k) return;
  e.preventDefault();
  step(...k);
};

/** Balls round one ball. Pull beside them to turn the whole; with `move` a ball in front can be pulled, with `pick` it can be chosen. */
export function BallHeap({ points, kinds, view, turn, move, pick, label, children }: { points: Vec[]; kinds: string[]; view: View; turn: (v: View) => void; move?: (i: number, to: Vec) => void; pick?: (i: number) => void; label: string; children?: ReactNode }) {
  const svg = useRef<SVGSVGElement>(null);
  const held = useRef<{ x: number; y: number; view: View; ball: number; off: [number, number] } | null>(null);
  const end = () => (held.current = null);
  const at = points.map((p) => seen(p, view));
  const by = (x: number, y: number, from = view) => turn({ yaw: (((from.yaw + x) % 360) + 360) % 360, tilt: clamp(from.tilt + y, -90, 90) });
  /** The place on the sphere of centres that is seen here, on the side of the reader. */
  const to = (i: number, u: number, v: number) => {
    const d = Math.hypot(u, v);
    move!(i, unseen(d >= 1 ? unit([u, v, 0]) : [u, v, Math.sqrt(1 - d * d)], view));
  };
  const down = (ball: number) => (e: PointerEvent<SVGGElement>) => {
    const p = place(svg.current!, e);
    held.current = { x: p.x, y: p.y, view, ball, off: ball < 0 ? [0, 0] : [at[ball][0] * 2 * R - p.x, -at[ball][1] * 2 * R - p.y] };
    e.currentTarget.setPointerCapture(e.pointerId);
    e.stopPropagation();
  };
  const go = (e: PointerEvent<SVGGElement>) => {
    const h = held.current;
    if (!h) return;
    const p = place(svg.current!, e);
    if (h.ball < 0) by((p.x - h.x) / 2, (p.y - h.y) / 2, h.view);
    else to(h.ball, (p.x + h.off[0]) / (2 * R), -(p.y + h.off[1]) / (2 * R));
  };
  const all = [{ i: -1, at: [0, 0, 0] as Vec }, ...at.map((p, i) => ({ i, at: p }))].sort((a, b) => a.at[2] - b.at[2] || a.i - b.i);
  return (
    <svg ref={svg} viewBox="-190 -186 380 372" className="art art--square balls" role="group" aria-label={label}>
      <g className="grab balls__turn" role="slider" tabIndex={0} aria-label="Turn the balls" aria-valuenow={Math.round(view.yaw)} onPointerDown={down(-1)} onPointerMove={go} onPointerUp={end} onPointerCancel={end} onKeyDown={keys((x, y) => by(x * 6, -y * 6))}>
        <circle r={182} className="hit" />
      </g>
      {all.map(({ i, at: [x, y, z] }) => {
        const free = i >= 0 && z > 0 && (move || pick);
        const body = (
          <>
            <circle r={R - 1} className={`ball ball--${i < 0 ? "middle" : kinds[i]}`} />
            <ellipse cx={-R * 0.34} cy={-R * 0.4} rx={R * 0.24} ry={R * 0.15} transform={`rotate(-38 ${n(-R * 0.34)} ${n(-R * 0.4)})`} className="ball__light" />
          </>
        );
        const where = { transform: `translate(${n(x * 2 * R)} ${n(-y * 2 * R)})` };
        if (!free) return <g key={i} {...where} className="ball__still">{body}</g>;
        return pick ? (
          <g key={i} {...where} className="ball__pick" role="button" tabIndex={0} aria-label={`Ball ${i + 1}`} aria-pressed={kinds[i] === "own"} onClick={() => pick(i)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), pick(i))}>
            {body}
          </g>
        ) : (
          <g key={i} {...where} className="grab ball__grab" role="slider" tabIndex={0} aria-label={`Ball ${i + 1}`} aria-valuenow={Math.round(x * 100)} aria-valuetext={kinds[i] === "crowded" ? "overlaps another" : "overlaps none"} onPointerDown={down(i)} onPointerMove={go} onPointerUp={end} onPointerCancel={end} onKeyDown={keys((a, b) => to(i, x + a * 0.03, y + b * 0.03))}>
            {body}
          </g>
        );
      })}
      {children}
    </svg>
  );
}
