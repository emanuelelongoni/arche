"use client";

import { useState } from "react";
import { round, Said } from "../ana-shared/plot";
import { apply, ONE, opposite, product, same, SMALL, type Point, type Table } from "./plane";
import "../set-complex/complex.css";
import { Entries } from "./table";

export const MOVES: [string, Table][] = [
  ["quarter turn", [0, -1, 1, 0]],
  ["half turn", [-1, 0, 0, -1]],
  ["mirror", [-1, 0, 0, 1]],
  ["stretch", [2, 0, 0, 1]],
  ["slide", [1, 0.5, 0, 1]],
  ["enlarge", [1.5, 0, 0, 1.5]],
];
const N = MOVES.length;
const [CELL, TALL, UNIT] = [300, 244, 31];

/** One letter in its little field. */
function Letter({ t, x, y }: { t: Table; x: number; y: number }) {
  const at = ([u, v]: Point) => `${round(x + CELL / 2 + u * UNIT)} ${round(y + TALL / 2 - v * UNIT)}`;
  return (
    <>
      <path className="cx-cross" d={`M${x + 24} ${y + TALL / 2}h${CELL - 48}M${x + CELL / 2} ${y + 10}v${TALL - 20}`} />
      <path className="ln-letter" d={SMALL.map((s) => "M" + s.map((p) => at(apply(t, p))).join("L")).join("")} />
    </>
  );
}

/** Two moves, one after the other, in both orders. The reader fills a board: for which pairs does the order not matter? */
export default function Moves() {
  const [[i, j], go] = useState([0, 2]);
  const [seen, see] = useState<number[]>([2, 2 * N]);
  const [[one, A], [two, B]] = [MOVES[i], MOVES[j]];
  const [AB, BA] = [product(A, B), product(B, A)];
  const equal = same(AB, BA);
  const all = seen.length === N * N;
  const hop = (x: number, y: number) => `M${x - 16} ${y + TALL / 2}h30m-9 -7l9 7l-9 7`;
  const open = (r: number, c: number) => {
    go([r, c]);
    see((s) => [...new Set([...s, r * N + c, c * N + r])]);
  };
  return (
    <>
      <p>
        Press a field of the board. It tries two moves in both orders, and keeps = if the order did not matter, or ≠ if it did. Before you press, say what you expect.
      </p>
      <div className="duo duo--even">
        <div className="ln-board" role="group" aria-label="Pairs of moves">
          {MOVES.map(([name], r) => (
            <div key={name} className="ln-board__row">
              <span>{name}</span>
              {MOVES.map(([other, t], c) => {
                const known = seen.includes(r * N + c);
                const fine = same(product(MOVES[r][1], t), product(t, MOVES[r][1]));
                return (
                  <button key={other} type="button" aria-pressed={r === i && c === j} data-known={known ? (fine ? "same" : "not") : undefined} aria-label={`${name} and ${other}${known ? (fine ? ": the order does not matter" : ": the order matters") : ""}`} onClick={() => open(r, c)}>
                    {known ? (fine ? "=" : "≠") : ""}
                  </button>
                );
              })}
            </div>
          ))}
          <p>{all ? "The board is full. Two rows have no ≠ at all. Which two, and why?" : "The columns have the same order as the rows."}</p>
        </div>
        <Said tall="11em">
          <p>
            <i>A</i> is the {one}, and <i>B</i> is the {two}.
          </p>
          <p className="tab4s">
            <span>
              <i>AB</i> = <Entries t={AB} name="A B" />
            </span>
            <span>
              <i>BA</i> = <Entries t={BA} name="B A" />
            </span>
          </p>
          <p>
            {i === j
              ? "The same move twice. Here there is only one order."
              : equal
                ? "Here the order does not matter."
                : opposite(AB, BA)
                  ? "The order matters. The two letters differ by half a turn."
                  : "The order matters. The two letters at the end are different."}
          </p>
        </Said>
      </div>
      <svg viewBox={`0 0 ${3 * CELL} ${2 * TALL + 72}`} className="art art--square" role="img" aria-label={`The letter F after ${two} and then ${one}, and after ${one} and then ${two}`}>
        {[
          [ONE, B, AB],
          [ONE, A, BA],
        ].map((row, r) => (
          <g key={r}>
            <text className="ln-row" x={4} y={r * (TALL + 36) + 24}>
              {r ? `BA: first ${one}, then ${two}` : `AB: first ${two}, then ${one}`}
            </text>
            {row.map((t, n) => (
              <Letter key={n} t={t} x={n * CELL} y={r * (TALL + 36) + 32} />
            ))}
            <path className="ln-hop" d={hop(CELL, r * (TALL + 36) + 32) + hop(2 * CELL, r * (TALL + 36) + 32)} />
          </g>
        ))}
      </svg>
    </>
  );
}
