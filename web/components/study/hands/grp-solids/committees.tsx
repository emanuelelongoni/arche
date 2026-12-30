"use client";

import { useState } from "react";
import { COMMITTEES, renaming, stay } from "./solids";
import "./solids.css";

const R = 118;
const corner = (d: number, r = R) => [160 + r * Math.cos((d * Math.PI) / 180), 168 - r * Math.sin((d * Math.PI) / 180)];
const mid = (a: number[], b: number[]) => [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2];
const [P1, P2, P4] = [corner(90), corner(210), corner(330)];
const AT: number[][] = [[], P1, P2, mid(P1, P2), P4, mid(P1, P4), mid(P2, P4), [160, 168]];
/** The ends of a straight line, or nothing for the circle 356. */
const far = (x: number, y: number) => Math.hypot(AT[x][0] - AT[y][0], AT[x][1] - AT[y][1]);
const ends = ([a, b, c]: number[]) => (a === 3 && b === 5 ? null : [[a, b], [a, c], [b, c]].sort((p, q) => far(q[0], q[1]) - far(p[0], p[1]))[0]);
const WHO = [1, 2, 4];

/** Say where the people 1, 2 and 4 go. The others follow, and one counts what stays. */
export default function Committees() {
  const [to, set] = useState<number[]>([]);
  const full = to.length === 3 ? renaming(to[0], to[1], to[2]) : null;
  const kept = full && stay(full);
  const free = (y: number) => !to.includes(y) && !(to.length === 2 && y === (to[0] ^ to[1]));
  const touch = (y: number) => to.length < 3 && free(y) && set([...to, y]);
  return (
    <div className="duo">
      <svg viewBox="0 0 320 270" className="art art--square solid" role="group" aria-label="Seven people and seven committees">
        {COMMITTEES.map((l) => {
          const cls = kept?.committees.includes(l) ? "stays" : undefined;
          const e = ends(l);
          return e ? <path key={l.join("")} className={cls} d={`M${AT[e[0]].map((x) => x.toFixed(1)).join(" ")}L${AT[e[1]].map((x) => x.toFixed(1)).join(" ")}`} /> : <circle key="356" className={cls ? "ring stays" : "ring"} cx={160} cy={168} r={R / 2} />;
        })}
        {[1, 2, 3, 4, 5, 6, 7].map((y) => {
          const who = full ? full.indexOf(y) + 1 : to.includes(y) ? WHO[to.indexOf(y)] : null;
          const can = to.length < 3 && free(y);
          return (
            <g
              key={y}
              className={can ? "seat seat--free" : "seat"}
              role={can ? "button" : undefined}
              tabIndex={can ? 0 : undefined}
              aria-label={can ? `Send ${WHO[to.length]} to the place of ${y}` : undefined}
              onClick={() => touch(y)}
              onKeyDown={(e) => {
                if (e.key !== "Enter" && e.key !== " ") return;
                e.preventDefault();
                touch(y);
              }}
            >
              <circle className={who === y ? "stays" : undefined} cx={AT[y][0].toFixed(1)} cy={AT[y][1].toFixed(1)} r={19} />
              <text x={AT[y][0].toFixed(1)} y={(AT[y][1] + 6).toFixed(1)}>
                {who ?? (full ? "" : y)}
              </text>
            </g>
          );
        })}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
        {full && kept ? (
          <>
            <p>
              The others had no choice: {full.map((y, i) => `${i + 1} → ${y}`).join(", ")}.
            </p>
            <p>
              {kept.people.length} {kept.people.length === 1 ? "person stays" : "people stay"}, and {kept.committees.length} {kept.committees.length === 1 ? "committee stays" : "committees stay"}. What stays is drawn thick.
            </p>
            <div className="choose">
              <button type="button" onClick={() => set([])}>
                Another renaming
              </button>
            </div>
          </>
        ) : (
          <>
            <p>Touch the place to which {WHO[to.length]} goes.{free([1, 2, 4][to.length]) ? " It may be its own." : ""}</p>
            {to.length === 2 && <p>{to[0] ^ to[1]} is not free. It is needed for 3, who sits with 1 and 2.</p>}
          </>
        )}
      </div>
    </div>
  );
}
