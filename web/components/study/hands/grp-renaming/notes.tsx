"use client";

import { useState } from "react";
import { COLUMNS, note } from "./days";
import { mul, show, type Perm } from "./perm";
import "./renaming.css";

const DAY = ["12|34", "13|24", "14|23"];
const AT = [[-19, -19], [19, -19], [19, 19], [-19, 19]];
const same = (a: Perm, b: Perm) => a.join() === b.join();
const says = (d: Perm) => {
  const moved = [0, 1, 2].filter((i) => d[i] !== i);
  if (!moved.length) return "all days stay";
  if (moved.length === 2) return `days ${moved.map((i) => i + 1).join(" and ")} change places`;
  return `the days go round, 1 to ${d[0] + 1}, ${d[0] + 1} to ${d[d[0]] + 1}`;
};

/** All shuffles of four teams, those with the same note in one column. The reader takes two of them and changes them within their columns. */
export default function Notes() {
  const [first, one] = useState<Perm>(COLUMNS[1][0]);
  const [second, two] = useState<Perm>(COLUMNS[2][0]);
  const [turn, next] = useState<0 | 1>(0);
  const both = mul(second, first);
  const days = note(both);
  return (
    <div className="duo notes">
      <div className="notes__table" role="group" aria-label="The 24 shuffles of four teams, in six boxes of the same note">
        {COLUMNS.map((c) => (
          <div key={show(c[0])} data-in={same(note(c[0]), days) || undefined}>
            {c.map((p) => (
              <button
                key={show(p)}
                type="button"
                aria-label={`${show(p)}, ${says(note(p))}`}
                data-a={same(p, first) || undefined}
                data-b={same(p, second) || undefined}
                data-c={same(p, both) || undefined}
                onClick={() => {
                  (turn ? two : one)(p);
                  next(turn ? 0 : 1);
                }}
              >
                {show(p)}
              </button>
            ))}
          </div>
        ))}
      </div>
      <div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p>
            <span className="lab">Anna sees</span> <b className="notes__a">{show(first)}</b>: {says(note(first))}.
          </p>
          <p>
            <span className="lab">Ben sees</span> <b className="notes__b">{show(second)}</b>: {says(note(second))}.
          </p>
          <p>
            <span className="lab">Together it is</span> <b>{show(both)}</b>: {says(days)}.
          </p>
          <svg viewBox="0 0 300 78" className="art renames" role="img" aria-label={`After both shuffles: ${says(days)}`}>
            {[0, 1, 2].map((d) => (
              <g key={d} transform={`translate(${50 + 100 * d} 28)`}>
                {[
                  [0, days[d] + 1],
                  [1, 2, 3].filter((k) => k !== days[d] + 1),
                ].map(([a, b]) => (
                  <line key={a} x1={AT[a][0]} y1={AT[a][1]} x2={AT[b][0]} y2={AT[b][1]} className="arc" />
                ))}
                {AT.map(([x, y], i) => (
                  <circle key={i} cx={x} cy={y} r={4} className="place place--left" />
                ))}
                <text y={46} style={{ fontSize: 13 }}>
                  {DAY[d]} →
                </text>
              </g>
            ))}
          </svg>
          <p>Touch another shuffle in the same box for {turn ? "Ben" : "Anna"}. The product changes, but it stays in the shaded box.</p>
        </div>
      </div>
    </div>
  );
}
