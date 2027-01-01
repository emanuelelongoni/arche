"use client";

import { useState } from "react";
import { listed } from "../alg-shared/press";
import { Choose } from "../kit";
import { not, opened, or, then, whole, type Open } from "./open";
import "../alg-shared/small.css";

const X = [22, 112, 202, 292, 382];
const GIVEN: { name: string; u: Open }[] = [
  { name: "right of 2", u: [false, false, false, false, true, true, true] },
  { name: "between 1 and 2", u: [false, false, true, false, false, false, false] },
  { name: "the whole line", u: Array(7).fill(true) },
  { name: "nothing", u: Array(7).fill(false) },
];
const said = (i: number) => (i % 2 ? `the point ${(i + 1) / 2}` : i === 0 ? "left of 1" : i === 6 ? "right of 3" : `between ${i / 2} and ${i / 2 + 1}`);

function Row({ s, y, press }: { s: Open; y: number; press?: (i: number) => void }) {
  return (
    <g>
      {[0, 1, 2, 3].map((k) => (
        <path key={k} d={`M${X[k] + (k ? 7 : 0)} ${y}H${X[k + 1] - (k < 3 ? 7 : 0)}`} stroke={s[2 * k] ? "var(--canopy)" : "var(--ink-4)"} strokeWidth={s[2 * k] ? 7 : 1.2} />
      ))}
      {[1, 2, 3].map((k) => (
        <circle key={k} cx={X[k]} cy={y} r={6} fill={s[2 * k - 1] ? "var(--canopy)" : "var(--air-2)"} stroke={s[2 * k - 1] ? "var(--canopy)" : "var(--ink-4)"} strokeWidth={1.4} />
      ))}
      {press &&
        [0, 2, 4, 6, 1, 3, 5].map((i) => {
          const k = i / 2;
          const [a, w] = i % 2 ? [X[(i + 1) / 2] - 15, 30] : [X[k], 90];
          return (
            <rect
              key={i}
              x={a}
              y={y - 22}
              width={w}
              height={44}
              fill="transparent"
              className="pressable"
              role="button"
              tabIndex={0}
              aria-pressed={s[i]}
              aria-label={`U contains ${said(i)}`}
              onClick={() => press(i)}
              onKeyDown={(e) => {
                if (e.key !== "Enter" && e.key !== " ") return;
                e.preventDefault();
                press(i);
              }}
            />
          );
        })}
    </g>
  );
}

/** Open sets of a line as values: the reader makes U, and sees what "not", "or" and "if" make of it. */
export default function OwnOpenSet() {
  const [u, put] = useState<Open>(GIVEN[1].u);
  const [no, say] = useState("");
  const [n, nn] = [not(u), not(not(u))];
  const mid = or(u, n);
  const missing = [1, 2, 3].filter((k) => !mid[2 * k - 1]);
  const press = (i: number) => {
    if (i % 2 && !u[i] && !(u[i - 1] && u[i + 1])) return say(`The point ${(i + 1) / 2} can only belong to U together with a small interval around it. Take the pieces on both sides first.`);
    say("");
    put(opened(u.map((o, j) => (i === j ? !o : o))));
  };
  const rows: [string, Open][] = [
    ["¬U", n],
    ["¬¬U", nn],
    ["U ∨ ¬U", mid],
    ["¬¬U → U", then(nn, u)],
  ];
  return (
    <>
      <p>Let the value of p be a set U that you make: press the pieces of the uppermost line, and the points between them.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.u.join() === u.join())} on={(i) => (put(GIVEN[i].u), say(""))} label="A set to begin with" />
      <svg viewBox="0 0 470 262" className="art art--square" role="group" aria-label="U and the values of four formulas" style={{ maxWidth: 640, margin: "10px 0 14px" }}>
        <Row s={u} y={34} press={press} />
        <text x={394} y={39} style={{ textAnchor: "start", fill: "var(--ink)", fontWeight: 600 }}>
          U
        </text>
        {[1, 2, 3].map((k) => (
          <text key={k} x={X[k]} y={70}>
            {k}
          </text>
        ))}
        {rows.map(([name, s], i) => (
          <g key={name}>
            <Row s={s} y={104 + i * 44} />
            <text x={394} y={109 + i * 44} style={{ textAnchor: "start", fill: "var(--ink)" }}>
              {name}
            </text>
          </g>
        ))}
      </svg>
      <div aria-live="polite" style={{ minHeight: "8.5em" }}>
        <p className="big">{no || (whole(mid) ? "Here “U or not U” is the whole line." : `“U or not U” misses ${missing.length > 1 ? `the points ${listed(missing)}` : `the point ${missing[0]}`}.`)}</p>
        <p>{whole(mid) ? "U has no border: it is everything or nothing. For such values one can decide." : `${missing.length > 1 ? "They do" : "It does"} not belong to U. And every interval around ${missing.length > 1 ? "one of them" : "it"} meets U, so ${missing.length > 1 ? "they do" : "it does"} not belong to ¬U either.`}</p>
        <p>{nn.join() === u.join() ? (whole(mid) ? "" : "¬¬U is U again, so this U does not refute “if not not p, then p”.") : "¬¬U is larger than U: a hole has been filled. So this U refutes “if not not p, then p” too."}</p>
      </div>
    </>
  );
}
