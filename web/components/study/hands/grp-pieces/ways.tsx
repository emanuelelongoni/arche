"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { primes, ways } from "./numbers";
import "./pieces.css";

const ALL = [60, 12, 30, 36, 64, 210];

/** The divisors of n, each with the number of ways from it down to 1. */
export default function Ways() {
  const [k, go] = useState(0);
  const [at, stand] = useState(ALL[0]);
  const n = ALL[k];
  const steps = primes(n).length;
  const divisors = Array.from({ length: n }, (_, i) => n - i).filter((d) => n % d === 0);
  const rows = Array.from({ length: steps + 1 }, (_, i) => divisors.filter((d) => primes(d).length === steps - i));
  const spot = (d: number): [number, number] => {
    const i = steps - primes(d).length;
    const row = rows[i];
    return [170 + (row.indexOf(d) - (row.length - 1) / 2) * (steps > 3 && row.length > 4 ? 56 : 84), 26 + (i * 268) / steps];
  };
  const below = [...new Set(primes(at))].map((p) => at / p);
  return (
    <>
      <Choose names={ALL.map(String)} at={k} on={(i) => (go(i), stand(ALL[i]))} label="Number of elements" />
      <div className="duo">
        <svg viewBox="0 0 340 320" className="art divisors" role="group" aria-label={`The divisors of ${n}`}>
          {divisors.flatMap((d) =>
            [...new Set(primes(d))].map((p) => {
              const [[x, y], [u, v]] = [spot(d), spot(d / p)];
              return <path key={`${d}-${p}`} d={`M${x} ${y}L${u} ${v}`} className={at % d === 0 ? "divisors__on" : "divisors__off"} />;
            }),
          )}
          {divisors.map((d) => {
            const [x, y] = spot(d);
            return (
              <g key={d} className="movers__one" role="button" tabIndex={0} aria-pressed={d === at} aria-label={`${d}: ${ways(d)} ways down`} onClick={() => stand(d)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), stand(d))}>
                <circle cx={x} cy={y} r={19} className={d === at ? "divisors__here" : "movers__in"} />
                <text x={x} y={y + 6}>
                  {d}
                </text>
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
          <p>
            From {at} there {ways(at) === 1 ? "is one way" : `are ${ways(at)} ways`} down to 1.
          </p>
          {at > 1 && (
            <p>
              The next step goes to {below.join(" or ")}{below.length > 1 && `, and ${below.map((d) => ways(d)).join(" + ")} = ${ways(at)}`}.
            </p>
          )}
          <p>Touch another divisor to begin there.</p>
        </div>
      </div>
    </>
  );
}
