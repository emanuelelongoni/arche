"use client";

import { useState } from "react";
import { Choose } from "../kit";
import "./aut.css";

const SIZES = [5, 6, 8];
/** place[x] is where the corner x lies. At first the corners 1 and 2 have changed their places. */
const first = (n: number) => Array.from({ length: n }, (_, x) => (x === 1 ? 2 : x === 2 ? 1 : x));
const list = (v: number[]) => (v.length < 2 ? v.join("") : `${v.slice(0, -1).join(", ")} and ${v[v.length - 1]}`);

/** The arrows from each corner to the next go with the corners when these change places: they show uru⁻¹. */
export default function Arrows() {
  const [place, set] = useState(() => first(5));
  const [held, hold] = useState<number | null>(null);
  const n = place.length;
  const spot = (p: number, r = 104) => [150 + r * Math.sin((2 * Math.PI * p) / n), 150 - r * Math.cos((2 * Math.PI * p) / n)].map((v) => Math.round(v * 10) / 10);
  const pick = (x: number) => {
    if (held === null) return hold(x);
    if (held !== x) set(place.map((p, y) => (y === held ? place[x] : y === x ? place[held] : p)));
    hold(null);
  };
  const jumps = place.map((p, x) => (place[(x + 1) % n] - p + n) % n);
  const kinds = [...new Set(jumps)].sort((a, b) => a - b);
  const a = kinds.length === 1 ? kinds[0] : 0;
  return (
    <>
      <Choose names={SIZES.map((m) => `${m} corners`)} at={SIZES.indexOf(n)} on={(i) => (set(first(SIZES[i])), hold(null))} label="Polygon" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square carried" role="group" aria-label="The corners in their places, with an arrow from each to the next; touch two corners to exchange them" data-even={a ? "" : undefined}>
          {place.map((p, x) => {
            const [[x0, y0], [x1, y1]] = [spot(p), spot(place[(x + 1) % n])];
            const d = Math.hypot(x1 - x0, y1 - y0);
            const [c, s] = [(x1 - x0) / d, (y1 - y0) / d];
            const [u, v] = [x1 - 23 * c, y1 - 23 * s];
            return <path key={x} d={`M${x0} ${y0}L${u} ${v}M${u - 11 * c - 6 * s} ${v - 11 * s + 6 * c}L${u} ${v}L${u - 11 * c + 6 * s} ${v - 11 * s - 6 * c}`} />;
          })}
          {place.map((_, p) => {
            const [u, v] = spot(p, 137);
            return (
              <text key={`place ${p}`} className="carried__place" x={u} y={v + 5} aria-hidden="true">
                {p}
              </text>
            );
          })}
          {place.map((p, x) => {
            const [u, v] = spot(p);
            return (
              <g key={x} role="button" tabIndex={0} aria-pressed={held === x} aria-label={`Corner ${x}, in place ${p}`} onClick={() => pick(x)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), pick(x))}>
                <circle cx={u} cy={v} r={20} />
                <text x={u} y={v + 7}>
                  {x}
                </text>
              </g>
            );
          })}
        </svg>
        <div>
          <p>Touch two corners to exchange them. The small numbers outside name the places.</p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
            {a ? (
              <p>
                <b>Every arrow goes {a === 1 ? "one place" : `${a} places`} on.</b> The turn r has become {a === 1 ? "r again" : a === n - 1 ? "the turn back by one place" : `the turn by ${a} places`}.
              </p>
            ) : (
              <p>The arrows go {list(kinds)} places on. They do not all do the same, so this is no turn.</p>
            )}
            {a > 1 && a < n - 1 && <p>The sides of the polygon have become a star.</p>}
          </div>
        </div>
      </div>
    </>
  );
}
