"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { at, tick } from "./nilpotent";
import "./nilpotent.css";

const SIZES = [3, 4, 5, 6, 7, 8];
const first = (n: number) => Array.from({ length: n }, (_, i) => (i ? 0 : 1));

/** Lamps in a circle. At each tick a lamp is then on exactly if it differed from its right neighbour. */
export default function Lamps() {
  const [{ rows, ticks }, set] = useState<{ rows: number[][]; ticks: number }>({ rows: [first(8)], ticks: 0 });
  const now = rows[rows.length - 1];
  const n = now.length;
  const lit = now.filter(Boolean).length;
  const go = (k: number) => {
    const next = [...rows];
    for (let j = 0; j < k; j++) next.push(tick(next[next.length - 1]));
    set({ rows: next.slice(-17), ticks: ticks + k });
  };
  const start = (row: number[]) => set({ rows: [row], ticks: 0 });
  return (
    <>
      <Choose names={SIZES.map(String)} at={SIZES.indexOf(n)} on={(i) => start(first(SIZES[i]))} label="The number of lamps" />
      <div className="duo">
        <svg viewBox="0 0 220 220" className="art nil__small" role="group" aria-label={`${n} lamps in a circle`}>
          <circle cx={110} cy={110} r={78} className="nil__ring" />
          {now.map((on, i) => {
            const [x, y] = at(i, n, 78, 110, 110);
            const flip = () => start(now.map((v, j) => (j === i ? 1 - v : v)));
            return (
              <g key={i} role="button" tabIndex={0} aria-pressed={!!on} aria-label={`Lamp ${i + 1}`} className="nil__key" onClick={flip} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), flip())}>
                <circle cx={x} cy={y} r={22} className="hit" />
                <circle cx={x} cy={y} r={14} className={on ? "nil__on" : "nil__off"} />
              </g>
            );
          })}
        </svg>
        <div className="duo__say" style={{ "--say": "14em" } as React.CSSProperties}>
          <div className="nil__rows" aria-hidden="true">
            {rows.map((r, i) => (
              <span key={i}>
                {r.map((v, j) => (
                  <i key={j} data-on={v || undefined} />
                ))}
              </span>
            ))}
          </div>
          <p aria-live="polite">
            {ticks === 0 ? "No tick yet." : `After ${ticks} ${ticks === 1 ? "tick" : "ticks"}.`} {lit === 0 ? "All lamps are dark." : `${lit} ${lit === 1 ? "lamp is" : "lamps are"} on.`}
          </p>
        </div>
      </div>
      <div className="choose">
        <button type="button" onClick={() => go(1)}>
          Tick
        </button>
        <button type="button" onClick={() => go(8)}>
          Eight ticks
        </button>
        <button type="button" onClick={() => start(first(n))}>
          One lamp on
        </button>
      </div>
    </>
  );
}
