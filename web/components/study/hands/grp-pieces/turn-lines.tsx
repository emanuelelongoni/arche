"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { keptLines } from "./numbers";
import "./pieces.css";

const PRIMES = [5, 3, 2, 7, 13];

/** The plane modulo p, a line through 0, and its image under the quarter turn. */
export default function TurnLines() {
  const [i, go] = useState(0);
  const p = PRIMES[i];
  const [k, set] = useState(1);
  const s = 260 / p;
  // the line of (k, 1), or for k = p the line of (1, 0)
  const line = Array.from({ length: p }, (_, t) => (k === p ? [t, 0] : [(k * t) % p, t]));
  const image = line.map(([x, y]) => [(p - y) % p, x]);
  const has = (l: number[][], x: number, y: number) => l.some(([a, b]) => a === x && b === y);
  const kept = image.every(([x, y]) => has(line, x, y));
  const v = k === p ? [1, 0] : [k, 1];
  const w = [(p - v[1]) % p, v[0]];
  const all = keptLines(p);
  return (
    <>
      <Choose names={PRIMES.map((q) => `p = ${q}`)} at={i} on={(n) => (go(n), set(1))} label="Prime number" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square lattice" role="img" aria-label={`The plane modulo ${p} with the line of (${v}) and its image`}>
          {Array.from({ length: p * p }, (_, m) => {
            const [x, y] = [m % p, Math.floor(m / p)];
            const [a, b] = [has(line, x, y), has(image, x, y)];
            const [cx, cy] = [20 + s * (x + 0.5), 280 - s * (y + 0.5)];
            const r = Math.min(11, s * 0.3);
            return (
              <g key={m}>
                <circle cx={cx} cy={cy} r={a ? r : 3} className={a ? "lattice__line" : "lattice__dot"} />
                {b && <circle cx={cx} cy={cy} r={r + 3.5} className="lattice__image" />}
              </g>
            );
          })}
        </svg>
        <div>
          <p>
            The line through 0 and the point ({v.join(", ")}). Number of the line: <Scrub value={k} min={0} max={p} label="Number of the line" on={set} />
          </p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
            <p>
              The turn carries ({v.join(", ")}) to ({w.join(", ")}), and the line to the points with a ring.
            </p>
            <p>{kept ? <b>The line is kept, and on it the turn multiplies by {k}.</b> : "The line is not kept."}</p>
            <p>
              Modulo {p} the equation λ² = −1 has {all.length === 0 ? "no solution, so the turn keeps no line" : all.length === 1 ? `one solution, ${all[0]}` : `the solutions ${all.join(" and ")}`}.
            </p>
          </div>
        </div>
      </div>
    </>
  );
}
