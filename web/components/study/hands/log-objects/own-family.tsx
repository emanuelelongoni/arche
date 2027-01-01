"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import "../alg-shared/small.css";

/** The reader fills some places over the numbers, and carries what lies there along a supposed equation. In the world of points all places are alike. */
export default function OwnFamily() {
  const [full, put] = useState([false, true, true, false, false, true]);
  const [m, setM] = useState(2);
  const [n, setN] = useState(5);
  const [points, setPoints] = useState(0);
  const f = points ? full.map(() => full[0]) : full;
  const apart = f[m] !== f[n];
  const [from, to] = f[m] ? [m, n] : [n, m];
  const x = (i: number) => 40 + i * 64;
  return (
    <>
      <p>
        Fill places over the numbers as you like, and suppose that <Scrub value={m} min={0} max={5} label="One number" on={setM} /> = <Scrub value={n} min={0} max={5} label="The other number" on={setN} />.
      </p>
      <Choose names={["with a type of types", "in the world of points"]} at={points} on={setPoints} label="The world" />
      <svg viewBox="0 0 400 150" className="art art--square" role="group" aria-label="A family of types over the numbers 0 to 5" style={{ maxWidth: 560, marginBottom: 14 }}>
        <path className="axis" d="M16 112H384" />
        {f.map((o, i) => (
          <g
            key={i}
            className="pressable"
            role="button"
            tabIndex={0}
            aria-pressed={o}
            aria-label={`The place over ${i}`}
            transform={`translate(${x(i)} 62)`}
            onClick={() => put(points ? full.map(() => !o) : full.map((v, j) => (i === j ? !v : v)))}
            onKeyDown={(e) => {
              if (e.key !== "Enter" && e.key !== " ") return;
              e.preventDefault();
              put(points ? full.map(() => !o) : full.map((v, j) => (i === j ? !v : v)));
            }}
          >
            <rect x={-23} y={-23} width={46} height={46} rx={8} fill="var(--air-2)" stroke={i === m || i === n ? "var(--other)" : "var(--moss)"} strokeWidth={i === m || i === n ? 2.5 : 1} />
            {o && <circle r={8} fill="var(--canopy)" />}
          </g>
        ))}
        {f.map((_, i) => (
          <text key={i} x={x(i)} y={136} style={i === m || i === n ? { fill: "var(--ink)", fontWeight: 600 } : undefined}>
            {i}
          </text>
        ))}
        {m !== n && (f[m] || f[n]) && <path className="hop hop-b" d={`M${x(from)} 34C${x(from)} 6 ${x(to)} 6 ${x(to)} 34`} />}
      </svg>
      <div aria-live="polite" style={{ minHeight: "9em" }}>
        <p className="big">{apart ? `Impossible. So ${m} is not ${n}.` : "Nothing impossible happens."}</p>
        <p>
          {m === n
            ? `This is ${m} = ${m}. No family can tell a number apart from itself.`
            : apart
              ? `A proof of ${m} = ${n} would carry the element over ${from} to the place over ${to}, and there nothing can be.`
              : f[m]
                ? `The element over ${m} is carried to the place over ${n}, and there it may be. This family does not tell the two apart.`
                : "Both places are empty, and there is nothing to carry. This family does not tell the two apart."}
        </p>
        <p>{points ? "Here a type cannot change from number to number: press one place, and all follow. So no family tells anything apart." : m !== n && !apart ? "Another family does. Change one of the two places." : ""}</p>
      </div>
    </>
  );
}
