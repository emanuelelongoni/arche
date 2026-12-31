"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { twoWays } from "./quaternion";
import "./portrait.css";

const n = (v: number) => v.toFixed(1);
const at = (k: number, m: number, r: number): [number, number] => [150 + r * Math.sin((2 * Math.PI * k) / m), 150 - r * Math.cos((2 * Math.PI * k) / m)];
const power = (k: number) => (k === 0 ? "e" : k === 1 ? <i>a</i> : <><i>a</i><sup>{k}</sup></>);

/** b reverses a, and b² is a chosen power of a. Is b·(b·b) the same as (b·b)·b? */
export default function Telephone() {
  const [m, order] = useState(6);
  const [t, square] = useState(1);
  const [one, two] = twoWays(m, t);
  const good = one === two;
  const p = at(t, m, 118);
  const row = (k: number) => (k ? <>{power(k)}<i>b</i></> : <i>b</i>);
  return (
    <div className="duo">
      <svg viewBox="0 0 300 300" className="art art--square portrait" role="img" aria-label={`The powers of a on the outer circle, the elements a to the k times b on the inner circle. b times b squared is number ${one} inside, b squared times b is number ${two} inside`}>
        <circle cx={150} cy={150} r={118} className="side side--pale" />
        <circle cx={150} cy={150} r={66} className="side side--pale" />
        {Array.from({ length: m }, (_, k) => {
          const [x, y] = at(k, m, 118);
          const [u, v] = at(k, m, 66);
          return (
            <g key={k}>
              <circle cx={n(x)} cy={n(y)} r={k === 0 || k === t ? 15 : 7} className="corner" />
              <circle cx={n(u)} cy={n(v)} r={k === 0 ? 13 : 7} className="corner" />
            </g>
          );
        })}
        <circle cx={n(at(one, m, 66)[0])} cy={n(at(one, m, 66)[1])} r={good ? 17 : 13} className="mark mark--one" />
        <circle cx={n(at(two, m, 66)[0])} cy={n(at(two, m, 66)[1])} r={13} className="mark mark--two" />
        <text x={150} y={37}>
          {t === 0 ? "e=b²" : "e"}
        </text>
        {t > 0 && (
          <text x={n(p[0])} y={n(p[1] + 6)}>
            b²
          </text>
        )}
        <text x={150} y={90}>
          b
        </text>
      </svg>
      <div>
        <p>
          The order of <i>a</i> is <Scrub value={m} min={3} max={12} label="Order of a" on={(v) => (order(v), t >= v && square(0))} />, and <i>b</i>² is the power of <i>a</i> with the exponent <Scrub value={t} min={0} max={m - 1} label="Exponent of b squared" on={square} />.
        </p>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p>
            <i>b</i> · <i>b</i>² = {row(one)}, because <i>b</i> reverses the powers of <i>a</i>.
          </p>
          <p>
            <i>b</i>² · <i>b</i> = {row(two)}.
          </p>
          <p>{good ? <b>Both are the same.</b> : <b>But both are b · b · b, so this cannot be.</b>}</p>
          {good && <p>{t === 0 ? `This is the group of the regular polygon with ${m} corners.` : `b² is the half turn, and the group has ${2 * m} elements. Only one of them has the order two.`}</p>}
        </div>
      </div>
    </div>
  );
}
