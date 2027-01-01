"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { PATTERNS, type P2 } from "./plane";
import "./centres.css";

const [W, H, S] = [480, 320, 105];
const RANGE = [-4, -3, -2, -1, 0, 1, 2, 3, 4];
const inside = ([x, y]: P2) => x > 12 && x < W - 12 && y > 12 && y < H - 12;

/** All centres of a pattern. Touch one, and all that a motion carries to it take its colour. */
export default function Kinds() {
  const [i, go] = useState(0);
  const [found, find] = useState<number[]>([]);
  const p = PATTERNS[i];
  const put = ([x, y]: P2, m: number, n: number): P2 => [W / 2 - 40 + S * (x + m * p.a[0] + n * p.b[0]), H / 2 + 30 - S * (y + m * p.a[1] + n * p.b[1])];
  const cells = RANGE.flatMap((m) => RANGE.map((n) => [m, n]));
  const spots = p.kinds.flatMap((k, j) => k.at.flatMap((c) => cells.map(([m, n]) => ({ j, at: put(c, m, n) })))).filter((s) => inside(s.at));
  const firsts = p.kinds.map((_, j) => spots.reduce((b, s, m) => (s.j === j && (b < 0 || Math.hypot(s.at[0] - W / 2, s.at[1] - H / 2) < Math.hypot(spots[b].at[0] - W / 2, spots[b].at[1] - H / 2)) ? m : b), -1));
  const touch = (j: number) => !found.includes(j) && find([...found, j]);
  const sum = found.reduce((t, j) => t + 1 - 1 / p.kinds[j].order, 0);
  const done = found.length === p.kinds.length;
  return (
    <>
      <Choose names={PATTERNS.map((x) => x.name)} at={i} on={(j) => (go(j), find([]))} label="Pattern" />
      <svg viewBox={`0 0 ${W} ${H}`} className="art centres-map" role="group" aria-label={`${p.name} with its centres`}>
        {cells.flatMap(([m, n]) =>
          p.sides.map(([a, b], k) => {
            const [u, v] = [put(a, m, n), put(b, m, n)];
            return inside([Math.min(Math.max(u[0], 13), W - 13), Math.min(Math.max(u[1], 13), H - 13)]) && <path key={`${m} ${n} ${k}`} d={`M${u.map((x) => x.toFixed(1)).join(" ")}L${v.map((x) => x.toFixed(1)).join(" ")}`} />;
          }),
        )}
        {spots.map((s, m) => {
          const at = found.indexOf(s.j);
          // One spot of each kind can be reached with the keyboard.
          const key = firsts[s.j] === m;
          return (
            <g
              key={m}
              className="spot"
              role={key ? "button" : undefined}
              tabIndex={key ? 0 : undefined}
              aria-label={key ? `Centre number ${s.j + 1}` : undefined}
              onClick={() => touch(s.j)}
              onKeyDown={(e) => {
                if (e.key !== "Enter" && e.key !== " ") return;
                e.preventDefault();
                touch(s.j);
              }}
            >
              <circle cx={s.at[0].toFixed(1)} cy={s.at[1].toFixed(1)} r={16} style={{ fill: "transparent", stroke: "none" }} />
              <circle className={at < 0 ? "unknown" : `kind-${at % 3}`} cx={s.at[0].toFixed(1)} cy={s.at[1].toFixed(1)} r={at === 3 ? 4 : 7.5} />
            </g>
          );
        })}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p>{found.length ? `Orders found: ${found.map((j) => p.kinds[j].order).join(", ")}.` : "Touch a centre. All centres of its kind take the same colour."}</p>
        {found.length > 0 && (
          <p>
            {found.map((j) => `(1 − 1/${p.kinds[j].order})`).join(" + ")} {done ? `= ${Math.round(sum * 1e6) / 1e6}. These are all kinds.` : `is about ${sum.toFixed(2)}. There are more kinds.`}
          </p>
        )}
      </div>
    </>
  );
}
