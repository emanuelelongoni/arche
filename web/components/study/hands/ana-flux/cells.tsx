"use client";

import { useState } from "react";
import { signed } from "../kit";
import { Act, Said, round } from "../ana-shared/plot";
import { N, border, turn } from "./fields";

const S = 100;
const [X, Y] = [(x: number) => 35 + S * x, (y: number) => 435 - S * y];

/** Small circulations are put together. Along a common side they cancel. */
export default function Cells() {
  const [on, setOn] = useState<Set<number>>(new Set([5]));
  const flip = (c: number) => {
    const next = new Set(on);
    if (!next.delete(c)) next.add(c);
    setOn(next);
  };
  const all = [...on].sort((a, b) => a - b).map((c) => turn(c % N, Math.floor(c / N)));
  const sides = border(on);
  const sum = all.reduce((a, b) => a + b, 0);
  return (
    <>
      <div className="duo">
        <svg viewBox="0 0 470 470" className="art art--square" role="group" aria-label="Sixteen cells">
          {Array.from({ length: N * N }, (_, c) => {
            const [i, j] = [c % N, Math.floor(c / N)];
            return (
              <g key={c} role="button" tabIndex={0} aria-pressed={on.has(c)} aria-label={`Cell ${c + 1}, circulation ${turn(i, j)}`} style={{ cursor: "pointer" }} onClick={() => flip(c)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), flip(c))}>
                <rect className={on.has(c) ? "rl-wash" : "rl-thin"} fill="transparent" x={X(i)} y={Y(j + 1)} width={S} height={S} />
                <text x={X(i) + S / 2} y={Y(j) - S / 2 + 6} textAnchor="middle">
                  {signed(turn(i, j))}
                </text>
              </g>
            );
          })}
          {sides.map(({ from, to, work }, i) => {
            const [a, b, c, d] = [X(from[0]), Y(from[1]), X(to[0]), Y(to[1])];
            const [u, v] = [(c - a) / S, (d - b) / S];
            const [p, q] = [(a + c) / 2 + 6 * u, (b + d) / 2 + 6 * v];
            return (
              <g key={i} style={{ pointerEvents: "none" }}>
                <path className="rl-b" d={`M${a} ${b}L${c} ${d}`} />
                <path className="rl-b" fill="none" d={`M${round(p - 9 * u + 6 * v)} ${round(q - 9 * v - 6 * u)}L${round(p)} ${round(q)}L${round(p - 9 * u - 6 * v)} ${round(q - 9 * v + 6 * u)}`} />
                <text x={(a + c) / 2 - 18 * v - 16 * u} y={(b + d) / 2 + 18 * u - 16 * v + 5} textAnchor="middle">
                  {signed(work)}
                </text>
              </g>
            );
          })}
        </svg>
        <Said tall="13em">
          <p>{all.length ? `The small circulations: ${all.map(signed).join(" + ").replaceAll("+ −", "− ")}${all.length > 1 ? ` = ${signed(sum)}` : ""}.` : "Choose some cells."}</p>
          <p className="big">Round the border the work is {signed(sides.reduce((a, s) => a + s.work, 0))}.</p>
          <p>
            {sides.length} sides count. {(4 * all.length - sides.length) / 2} inner {4 * all.length - sides.length === 2 ? "side has" : "sides have"} cancelled.
          </p>
          <p className="hands__acts">
            <Act on={() => setOn(new Set(Array.from({ length: N * N }, (_, i) => i)))}>All cells</Act>
            <Act on={() => setOn(new Set())}>None</Act>
          </p>
        </Said>
      </div>
      <p className="lab">Press cells to add them or to take them away. The number in a cell is the work round it, counterclockwise. Try to leave a hole.</p>
    </>
  );
}
