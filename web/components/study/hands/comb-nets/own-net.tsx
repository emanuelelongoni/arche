"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { list, onRing, pressed, times } from "./board";
import { connected, gates, isException, isRing, key, reach, twoColours, type Line } from "./nets";
import "./nets.css";

const ring = (n: number): Line[] => Array.from({ length: n }, (_, i) => [i, (i + 1) % n]);
const GIVEN: { name: string; n: number; lines: Line[] }[] = [
  { name: "a ring", n: 6, lines: ring(6) },
  { name: "two squares", n: 6, lines: [...ring(6), [0, 3]] },
  { name: "two triangles", n: 5, lines: [[0, 1], [1, 2], [2, 0], [0, 3], [3, 4], [4, 0]] },
  { name: "a wheel", n: 6, lines: [[1, 2], [2, 3], [3, 4], [4, 5], [5, 1], [0, 1], [0, 2], [0, 3], [0, 4], [0, 5]] },
];
const all = (lines: Line[]) => lines.map(([a, b]) => key(a, b)).sort().join(" ");
const factorial = (n: number): number => (n < 2 ? 1 : n * factorial(n - 1));

/** What the search finds, and which of the three obstacles stands in the way. */
export function verdict(n: number, lines: Line[]) {
  if (!connected(n, lines)) return { big: "This net falls apart.", more: "Some places cannot be reached from others. Join them first." };
  const { orders, classes } = reach(n, lines);
  const total = factorial(n - 1);
  const cut = gates(n, lines);
  const two = twoColours(n, lines);
  const big = classes === 1 ? `Every position can be reached.` : `${orders} of ${total} orders. ${times(classes, "class", "classes")}.`;
  const why = [];
  if (isRing(n, lines) && n > 3) why.push("It is a single ring, so the tiles can only follow one another.");
  else if (cut.length) why.push(cut.length === 1 ? `The place ${cut[0]} is a gate.` : `The places ${list(cut.map(String))} are gates.`);
  if (two && !isRing(n, lines) && classes > 1) why.push("Two colours are enough, so only even permutations are possible.");
  if (classes === 1) return { big, more: `All ${total === 1 ? "" : `${total} `}orders of the ${n - 1} tiles, from any one of them.` };
  if (!why.length) return { big, more: isException(n, lines) ? "It is no ring, two colours are not enough, and there is no gate. None of the three reasons applies, and still most orders are out of reach." : "" };
  return { big, more: why.join(" ") };
}

/** The reader draws a net with three to seven places, and a search through all positions answers. */
export default function OwnNet() {
  const [{ n, lines }, put] = useState(GIVEN[1]);
  const [from, take] = useState<number | null>(null);
  const at = onRing(n, 150);
  const press = (s: number) => {
    if (from === null) return take(s);
    take(null);
    if (from === s) return;
    const k = key(from, s);
    const without = lines.filter(([a, b]) => key(a, b) !== k);
    put({ name: "", n, lines: without.length < lines.length ? without : [...lines, [from, s]] });
  };
  const { big, more } = verdict(n, lines);
  return (
    <>
      <p>
        <Scrub
          value={n}
          min={3}
          max={7}
          px={26}
          label="Number of places"
          on={(m) => {
            take(null);
            put({ name: "", n: m, lines: lines.filter(([a, b]) => a < m && b < m) });
          }}
        />{" "}
        places. Press two of them to draw a line, and press the same two again to take it away.
      </p>
      <Choose
        names={GIVEN.map((g) => g.name)}
        at={GIVEN.findIndex((g) => g.n === n && all(g.lines) === all(lines))}
        on={(i) => {
          take(null);
          put(GIVEN[i]);
        }}
        label="A net to begin with"
      />
      <div className="duo">
        <svg viewBox="0 0 460 400" className="art art--square net" role="group" aria-label={`A net with the lines ${all(lines) || "none"}`}>
          {lines.map(([a, b]) => (
            <line key={key(a, b)} x1={at[a][0]} y1={at[a][1]} x2={at[b][0]} y2={at[b][1]} className="net__line" />
          ))}
          {at.map(([x, y], s) => (
            <g key={s} className="net__press" transform={`translate(${x} ${y})`} {...pressed(() => press(s))} aria-pressed={from === s} aria-label={`Place ${s}`}>
              <circle r={22} />
              <text y={6}>{s}</text>
            </g>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="lab">{from === null ? "found by going through all positions" : `from ${from} to which place?`}</p>
          <p className="big">{big}</p>
          <p>{more}</p>
        </div>
      </div>
    </>
  );
}
