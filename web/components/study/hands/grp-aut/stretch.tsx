"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import "./aut.css";

const SIZES = [5, 7, 8, 9, 12];
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);

/** The corners of a polygon, each moved from x to ax, with the old sides drawn again. */
export default function Stretch() {
  const [i, go] = useState(2);
  const [k, set] = useState(1);
  const n = SIZES[i];
  const units = Array.from({ length: n }, (_, a) => a).filter((a) => gcd(a, n) === 1);
  const a = units[Math.min(k, units.length - 1)];
  const spot = (x: number, r = 100) => [150 + r * Math.sin((2 * Math.PI * x) / n), 150 - r * Math.cos((2 * Math.PI * x) / n)].map((v) => v.toFixed(1));
  return (
    <>
      <Choose names={SIZES.map((m) => `${m} corners`)} at={i} on={(j) => (go(j), set(1))} label="Polygon" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square stretch" role="img" aria-label={`The corner x lies at the place ${a}x`}>
          {Array.from({ length: n }, (_, x) => {
            const [[p, q], [u, v]] = [spot((a * x) % n), spot((a * (x + 1)) % n)];
            return <path key={x} d={`M${p} ${q}L${u} ${v}`} />;
          })}
          {Array.from({ length: n }, (_, x) => {
            const [[p, q], [u, v]] = [spot((a * x) % n), spot((a * x) % n, 126)];
            return (
              <g key={x}>
                <circle cx={p} cy={q} r={6} />
                <text x={u} y={Number(v) + 7}>
                  {x}
                </text>
              </g>
            );
          })}
        </svg>
        <div>
          <p>
            The corner x goes to the place ax modulo {n}, with a = <Scrub value={a} min={units[0]} max={units[units.length - 1]} label="Factor a" on={(v) => set(units.reduce((b, u, j) => (Math.abs(u - v) < Math.abs(units[b] - v) || (Math.abs(u - v) === Math.abs(units[b] - v) && v > a) ? j : b), 0))} />
          </p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
            <p>
              Conjugation carries the turn by one step to the turn by {a === 1 ? "one step" : `${a} steps`}.
            </p>
            <p>{a === 1 || a === n - 1 ? "The sides are sides again. This is a motion of the polygon." : "The sides become a star. No motion of the plane does this."}</p>
          </div>
        </div>
      </div>
    </>
  );
}
