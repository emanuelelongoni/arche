"use client";

import { useState } from "react";
import { below, stairs } from "./weights";
import "./inequalities.css";

const FIRST = [9, 4, 3, 3, 1];
const [L, WIDE, FLOOR, COIN] = [24, 40, 316, 15];
const [SL, SW, SH] = [262, 36, 13.2];
const X = (k: number) => SL + k * SW;
const Y = (v: number) => FLOOR - v * SH;
const way = (v: number[]) => `M${[0, ...stairs(v)].map((s, k) => `${X(k)} ${Y(s).toFixed(1)}`).join("L")}`;
const CURVES = [
  { name: "u²", f: (u: number) => u * u },
  { name: "|u − 4|", f: (u: number) => Math.abs(u - 4) },
  { name: "2ᵘ", f: (u: number) => 2 ** u },
];
const total = (v: number[], f: (u: number) => number) => v.reduce((s, u) => s + f(u), 0);

/** Five people with coins. One coin at a time goes from one to another, and the sums of the largest numbers are drawn beside it. */
export default function Transfers() {
  const [v, setV] = useState(FIRST);
  const [from, setFrom] = useState<number | null>(null);
  const [said, setSaid] = useState("Choose who gives, and then who gets.");
  const take = (i: number) => {
    if (from === null) {
      if (v[i] === 0) return setSaid("Nobody can give who has nothing.");
      setSaid("And who gets the coin?");
      return setFrom(i);
    }
    setFrom(null);
    if (from === i) return setSaid("Choose who gives, and then who gets.");
    const d = v[from] - v[i];
    setSaid(d > 1 ? "A transfer from a richer one to a poorer one." : d === 1 ? "The two have only changed places." : d === 0 ? "They had the same, and now they are different. This is no transfer of our kind." : "A poorer one has given to a richer one. This is no transfer of our kind.");
    setV(v.map((c, k) => (k === from ? c - 1 : k === i ? c + 1 : c)));
  };
  const moved = v.some((c, i) => c !== FIRST[i]);
  return (
    <div className="duo">
      <svg viewBox="0 0 460 350" className="art art--square" role="group" aria-label={`Five people with ${v.join(", ")} coins. Beside them the sums of the largest numbers, ${stairs(v).join(", ")}, and at the start ${stairs(FIRST).join(", ")}`}>
        {v.map((c, i) => (
          <g
            key={i}
            role="button"
            tabIndex={0}
            aria-pressed={from === i}
            aria-label={`Person ${i + 1}, with ${c} coins`}
            className="ai-column"
            onClick={() => take(i)}
            onKeyDown={(e) => {
              if (e.key !== "Enter" && e.key !== " ") return;
              e.preventDefault();
              take(i);
            }}
          >
            <rect x={L + i * WIDE + 1} y={16} width={WIDE - 2} height={FLOOR + 12} rx={8} className={from === i ? "ai-frame ai-frame--on" : "ai-frame"} />
            {Array.from({ length: c }, (_, k) => (
              <rect key={k} x={L + i * WIDE + 7} y={FLOOR - (k + 1) * COIN + 1} width={WIDE - 14} height={COIN - 3} rx={5} className="ai-block" />
            ))}
            <text x={L + (i + 0.5) * WIDE} y={FLOOR + 22}>
              {c}
            </text>
          </g>
        ))}
        <path className="axis" d={`M${SL} ${FLOOR}H${X(5)}`} />
        <path className="ai-pale" d={way(FIRST)} />
        <path className="ai-other" d={way(v)} />
        {stairs(v).map((s, k) => (
          <circle key={k} cx={X(k + 1)} cy={Y(s).toFixed(1)} r={5} className="ai-full--b" />
        ))}
        {[1, 2, 3, 4, 5].map((k) => (
          <text key={k} x={X(k)} y={FLOOR + 22}>
            {k}
          </text>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "19em" } as React.CSSProperties}>
        <p className="big">{said}</p>
        <p>
          The largest ones together have {stairs(v).join(", ")}. At the start it was {stairs(FIRST).join(", ")}, the pale line.
        </p>
        {CURVES.map(({ name, f }) => (
          <p key={name}>
            The sum of the {name} was {total(FIRST, f)}, and is {total(v, f)}.
          </p>
        ))}
        {moved && <p>{below(v, FIRST) ? "No convex curve has a larger sum now than at the start." : below(FIRST, v) ? "No convex curve has a smaller sum now than at the start." : "Now there are convex curves with a larger sum than at the start, and others with a smaller one."}</p>}
        {moved && (
          <p className="hands__acts">
            <button type="button" className="btn" onClick={() => (setV(FIRST), setFrom(null), setSaid("Choose who gives, and then who gets."))}>
              Back to the start
            </button>
          </p>
        )}
      </div>
    </div>
  );
}
