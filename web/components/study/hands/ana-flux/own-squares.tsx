"use client";

import { useState } from "react";
import { Choose, signed } from "../kit";
import "../ana-rates/rates.css";
import "./lake.css";
import { border, coloured, upright, type Sheet } from "./squares";

const [WIDE, HIGH, U, L, FLOOR] = [7, 5, 56, 34, 300];
const sheet = (rows: string[]): Sheet => ({ wide: WIDE, high: HIGH, on: [...rows].reverse().flatMap((r) => [...r].map((c) => c === "#")) });
const GIVEN = [
  { name: "two neighbours", s: sheet([".......", ".......", "..##...", ".......", "......."]) },
  { name: "a lake", s: sheet(["..###..", ".####..", "#####..", ".######", "...##.."]) },
  { name: "with an island", s: sheet([".####..", ".#..#..", ".#..##.", ".#####.", "......."]) },
  { name: "nothing", s: sheet([".......", ".......", ".......", ".......", "......."]) },
];
const X = (i: number) => L + i * U;
const Y = (j: number) => FLOOR - j * U;

/** Squares that the reader colours. Each is walked round, and only the border is left. */
export default function OwnSquares() {
  const [s, put] = useState(GIVEN[0].s);
  const press = (i: number, j: number) => put((o) => ({ ...o, on: o.on.map((v, k) => (k === j * WIDE + i ? !v : v)) }));
  const { sides, twice } = border(s);
  const { up, down, work } = upright(s);
  const n = s.on.filter(Boolean).length;
  return (
    <>
      <p>Press squares to colour them or to clear them. Each coloured square is walked round once, with its inside on the left.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.s.on.every((v, i) => v === s.on[i]))} on={(i) => put(GIVEN[i].s)} label="Squares to begin with" />
      <div className="duo">
        <svg viewBox="0 0 460 350" className="art art--square" role="group" aria-label={`Squared paper with ${n} coloured squares`}>
          {s.on.map((on, k) => {
            const [i, j] = [k % WIDE, Math.floor(k / WIDE)];
            return (
              <g
                key={k}
                className="square"
                role="checkbox"
                aria-checked={on}
                aria-label={`Column ${i + 1}, row ${j + 1}`}
                tabIndex={0}
                onClick={() => press(i, j)}
                onKeyDown={(e) => {
                  if (e.key !== " " && e.key !== "Enter") return;
                  e.preventDefault();
                  press(i, j);
                }}
              >
                <rect className={on ? "paper paper--on" : "paper"} x={X(i)} y={Y(j + 1)} width={U} height={U} />
              </g>
            );
          })}
          <g pointerEvents="none">
            {s.on.map((on, k) => {
              const [i, j] = [k % WIDE, Math.floor(k / WIDE)];
              return on && coloured(s, i + 1, j) ? <path key={k} className="axis" d={`M${X(i + 1) - 4} ${Y(j) - 10}v${20 - U}m-4 7l4 -7l4 7M${X(i + 1) + 4} ${Y(j + 1) + 10}v${U - 20}m-4 -7l4 7l4 -7`} /> : null;
            })}
            {sides.map(({ from, to }) => {
              const [dx, dy] = [to[0] - from[0], from[1] - to[1]];
              const [mx, my] = [(X(from[0]) + X(to[0])) / 2, (Y(from[1]) + Y(to[1])) / 2];
              return <path key={`${from} ${to}`} className="with" style={{ strokeWidth: 2.4 }} d={`M${X(from[0])} ${Y(from[1])}L${X(to[0])} ${Y(to[1])}M${mx - 5 * dx - 5 * dy} ${my - 5 * dy + 5 * dx}L${mx + 4 * dx} ${my + 4 * dy}L${mx - 5 * dx + 5 * dy} ${my - 5 * dy - 5 * dx}`} />;
            })}
            {Array.from({ length: WIDE + 1 }, (_, i) => (
              <text key={i} x={X(i)} y={FLOOR + 28}>
                {i}
              </text>
            ))}
            <text x={X(WIDE) + 16} y={FLOOR + 28} className="sym">
              x
            </text>
          </g>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">{n ? `${n} ${n === 1 ? "square" : "squares"}, and the border walk tells it.` : "No square, no walk."}</p>
          <p>
            {n
              ? `${4 * n} sides are walked. ${twice ? `${2 * twice} of these walks cancel in pairs, on ${twice} inner ${twice === 1 ? "side" : "sides"}. ` : "No two squares have a side in common, so nothing cancels. "}${sides.length} are left.`
              : "Colour some squares."}
          </p>
          <p>
            For the arrows (0, x) an upright side counts its x if it is walked up, and −x if it is walked down. On the border this gives {up} − {down} = {signed(work)}, the number of the squares.
          </p>
        </div>
      </div>
    </>
  );
}
