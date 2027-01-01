"use client";

import { useState } from "react";
import { Several, listed } from "../alg-shared/press";
import { Scrub } from "../kit";
import { gcd } from "./heaps";
import { missing } from "./yes-no";
import "../alg-shared/small.css";

const [FROM, TO] = [-6, 24];
const x = (v: number) => 12 + (v - FROM) * 15;

/** Two numbers on a sheet, and the keys that may be pressed: what can stand there in the end. */
export default function Sheet() {
  const [a, setA] = useState(4);
  const [b, setB] = useState(7);
  const [on, put] = useState([false, false]);
  const [minus, one] = on;
  const d = one ? 1 : gcd(a, b);
  const gone = one || minus ? [] : missing(a, b);
  const can = (v: number) => v % d === 0 && (minus || (v > 0 && !gone.includes(v)));
  const line = [...Array(TO - FROM + 1).keys()].map((i) => i + FROM);
  const kind = d === 1 ? "number" : `multiple of ${d}`;
  return (
    <>
      <p>
        On the sheet stand <Scrub value={a} min={1} max={12} label="The first number" on={setA} /> and <Scrub value={b} min={1} max={12} label="The second number" on={setB} />. The key + is always there. Which others shall there be?
      </p>
      <Several names={["−", "1"]} on={on} flip={(i) => put(on.map((o, j) => (i === j ? !o : o)))} label="Further keys" />
      <svg viewBox={`0 0 ${x(TO) + 12} 74`} className="art" role="img" aria-label="Which numbers can stand on the sheet">
        {line.map((v) => (
          <g key={v}>
            <circle cx={x(v)} cy={24} r={6} fill={can(v) ? "var(--canopy)" : "none"} stroke={can(v) ? "none" : "var(--ink-4)"} />
            {(v === a || v === b) && <circle cx={x(v)} cy={24} r={11} className="goal" />}
            {v % 10 === 0 && (
              <text x={x(v)} y={60}>
                {v < 0 ? `−${-v}` : v}
              </text>
            )}
          </g>
        ))}
      </svg>
      <div aria-live="polite" style={{ minHeight: "5.2em" }}>
        <p className="big">{minus ? (d === 1 ? "Every integer." : `All multiples of ${d}, and nothing else.`) : gone.length ? `${gone.length === 1 ? "One gap" : `${gone.length} gaps`}, the last at ${gone.at(-1)}.` : d === 1 ? "Every positive number." : `All positive multiples of ${d}.`}</p>
        <p>
          {minus
            ? one
              ? "With +, − and 1 one can write down every integer, whatever stood there first."
              : `Also 0 and the negative ones. ${d === 1 ? "Your two numbers have no common divisor but 1." : `The number ${d} is the greatest common divisor of your two.`}`
            : one
              ? "1, 1 + 1, 1 + 1 + 1 and so on. But nothing leads to 0 or below."
              : gone.length
                ? `${gone.length === 1 ? `The positive ${kind} ${gone[0]} never occurs` : gone.length > 12 ? `The positive ${kind}s ${gone.slice(0, 10).join(", ")} and ${gone.length - 10} more never occur` : `The positive ${kind}s ${listed(gone)} never occur`}. After the last gap none is missing. With the key − they would all be there.`
                : `One of your numbers divides the other, so sums give no more than its multiples.`}
        </p>
      </div>
    </>
  );
}
