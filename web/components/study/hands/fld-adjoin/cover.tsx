"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { lineOf, missed, on } from "./cover-lines";
import "./adjoin.css";

const PRIMES = [2, 3, 5, 7];

/** The reader covers the plane over a small field with lines through 0, and sees when it is full. */
export default function Cover() {
  const [i, setI] = useState(2);
  const [lines, setLines] = useState<number[]>([1]);
  const p = PRIMES[i];
  const left = missed(p, lines);
  const press = (l: number) => setLines(lines.includes(l) ? lines.filter((x) => x !== l) : [...lines, l]);
  const [W, gap] = [360, Math.min(62, 250 / (p - 1 || 1))];
  const at = (x: number, y: number) => ({ cx: W / 2 + (x - (p - 1) / 2) * gap, cy: 150 - (y - (p - 1) / 2) * gap });
  const full = left.length === 0;
  return (
    <>
      <Choose
        names={PRIMES.map((q) => `${q} numbers`)}
        at={i}
        on={(k) => {
          setI(k);
          setLines([1]);
        }}
        label="How many numbers the field has"
      />
      <p>
        The plane over the remainders modulo {p}. Press any point other than 0 to take the line through it and 0, or to give it back.
      </p>
      <div className="duo">
        <svg viewBox={`0 0 ${W} 300`} className="art" role="group" aria-label={`A plane with ${p * p} points`}>
          {Array.from({ length: p * p }, (_, k) => {
            const [x, y] = [k % p, Math.floor(k / p)];
            const { cx, cy } = at(x, y);
            if (!x && !y)
              return (
                <g key={k}>
                  <circle cx={cx} cy={cy} r={10} className={lines.length ? "adj__disc" : "hole"} />
                  <text x={cx} y={cy + 6} className="adj__no adj__no--0">
                    0
                  </text>
                </g>
              );
            const l = lineOf(p, x, y);
            const n = lines.findIndex((m) => on(p, m, x, y));
            return (
              <g key={k} className="adj__root" role="button" tabIndex={0} aria-pressed={n >= 0} aria-label={`The point ${x}, ${y}`} onClick={() => press(l)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), press(l))}>
                <circle cx={cx} cy={cy} r={Math.min(22, gap / 2)} className="hit" />
                <circle cx={cx} cy={cy} r={n >= 0 ? Math.min(15, gap / 2.5) : 7} className={n >= 0 ? `adj__cell adj__cell--${n === 0 ? 0 : 1 + (n % 5)}` : "hole"} />
                {n >= 0 && (
                  <text x={cx} y={cy + 6} className={`adj__no adj__no--${n === 0 ? 0 : 1 + (n % 5)}`}>
                    {n + 1}
                  </text>
                )}
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">{full ? `${lines.length} lines fill the plane.` : `${lines.length === 1 ? "One line" : `${lines.length} lines`}, and ${left.length} ${left.length === 1 ? "point is" : "points are"} missed.`}</p>
          <p>
            {full
              ? `This needs a finite field. Here a line has only ${p} points, and there are only ${p + 1} directions.`
              : lines.length === p
                ? `Even ${p} lines are too few. The points that are missed lie on one line, the last direction.`
                : `The first line takes ${p} points. Each further line takes ${p - 1} new ${p === 2 ? "point" : "points"}, for two lines have only 0 in common.`}
          </p>
          <p>{full ? "Over the rational numbers there are infinitely many directions, and no finite number of lines is enough." : ""}</p>
        </div>
      </div>
    </>
  );
}
