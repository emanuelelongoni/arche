"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { round, Said } from "../ana-shared/plot";
import { apply, ONE, opposite, product, same, SMALL, type Point, type Table } from "./plane";
import "../set-complex/complex.css";
import { Entries } from "./table";

const MOVES: [string, Table][] = [
  ["quarter turn", [0, -1, 1, 0]],
  ["mirror", [-1, 0, 0, 1]],
  ["stretch", [2, 0, 0, 1]],
  ["slide", [1, 0.5, 0, 1]],
  ["enlarge", [1.5, 0, 0, 1.5]],
];
const [CELL, TALL, UNIT] = [300, 244, 31];

/** One letter in its little field. */
function Letter({ t, x, y }: { t: Table; x: number; y: number }) {
  const at = ([u, v]: Point) => `${round(x + CELL / 2 + u * UNIT)} ${round(y + TALL * 0.6 - v * UNIT)}`;
  return (
    <>
      <path className="cx-cross" d={`M${x + 24} ${y + TALL * 0.6}h${CELL - 48}M${x + CELL / 2} ${y + 10}v${TALL - 20}`} />
      <path className="ln-letter" d={SMALL.map((s) => "M" + s.map((p) => at(apply(t, p))).join("L")).join("")} />
    </>
  );
}

/** Two moves, one after the other, in both orders. */
export default function Moves() {
  const [i, one] = useState(0);
  const [j, two] = useState(1);
  const [A, B] = [MOVES[i][1], MOVES[j][1]];
  const [AB, BA] = [product(A, B), product(B, A)];
  const equal = same(AB, BA);
  const names = MOVES.map((m) => m[0]);
  const hop = (x: number, y: number) => `M${x - 16} ${y + TALL * 0.6}h30m-9 -7l9 7l-9 7`;
  return (
    <>
      <p>
        Choose two moves, <i>A</i> and <i>B</i>.
      </p>
      <Choose names={names} at={i} on={one} label="The move A" />
      <Choose names={names} at={j} on={two} label="The move B" />
      <svg viewBox={`0 0 ${3 * CELL} ${2 * TALL + 72}`} className="art art--square" role="img" aria-label={`The letter F after ${names[j]} and then ${names[i]}, and after ${names[i]} and then ${names[j]}`}>
        {[
          [ONE, B, AB],
          [ONE, A, BA],
        ].map((row, r) => (
          <g key={r}>
            <text className="ln-row" x={4} y={r * (TALL + 36) + 24}>
              {r ? "first A, then B" : "first B, then A"}
            </text>
            {row.map((t, n) => (
              <Letter key={n} t={t} x={n * CELL} y={r * (TALL + 36) + 32} />
            ))}
            <path className="ln-hop" d={hop(CELL, r * (TALL + 36) + 32) + hop(2 * CELL, r * (TALL + 36) + 32)} />
          </g>
        ))}
      </svg>
      <Said tall="8em">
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
                : "The order matters: the two letters at the end are different."}
        </p>
      </Said>
    </>
  );
}
