"use client";

import { useState, type ReactNode } from "react";
import { Choose } from "../kit";
import { ask, ends, type Ask, type Table } from "./tables";
import "../alg-shared/small.css";

const NAME = ["p", "q", "r"];
const ORDERS = [[0, 1, 2], [1, 0, 2], [2, 0, 1]];
const eight = (f: (p: number, q: number, r: number) => boolean): Table => [0, 1, 2, 3, 4, 5, 6, 7].map((l) => f(l >> 2, (l >> 1) & 1, l & 1));
const GIVEN = [
  { name: "at least two", t: eight((p, q, r) => p + q + r > 1) },
  { name: "if p, then q, else r", t: eight((p, q, r) => !!(p ? q : r)) },
  { name: "an odd number of them", t: eight((p, q, r) => (p + q + r) % 2 === 1) },
];

function Tree({ a, x, y, wide }: { a: Ask; x: number; y: number; wide: number }): ReactNode {
  if ("leaf" in a)
    return (
      <g transform={`translate(${x} ${y})`}>
        <rect x={-14} y={-14} width={28} height={28} rx={6} fill={a.leaf ? "var(--canopy)" : "var(--air-2)"} stroke="var(--canopy)" />
        <text dominantBaseline="central" style={{ fill: a.leaf ? "#fff" : "var(--ink)", fontWeight: 600 }}>
          {a.leaf ? 1 : 0}
        </text>
      </g>
    );
  return (
    <g>
      {[a.yes, a.no].map((b, i) => {
        const u = x + (i ? wide : -wide);
        return (
          <g key={i}>
            <path className="axis" d={`M${x} ${y}L${u} ${y + 66}`} />
            <text x={(x + u) / 2 + (i ? 1 : -1) * (wide > 120 ? 12 : 7)} y={y + 30} style={{ textAnchor: i ? "start" : "end" }}>
              {i ? "no" : "yes"}
            </text>
            <Tree a={b} x={u} y={y + 66} wide={wide / 2} />
          </g>
        );
      })}
      <circle cx={x} cy={y} r={17} fill="var(--air-2)" stroke="var(--moss)" />
      <text x={x} y={y} dominantBaseline="central" style={{ fill: "var(--ink)", fontStyle: "italic", fontSize: 17 }}>
        {NAME[a.ask]}
      </text>
    </g>
  );
}

/** A table for three letters, and the two formulas that the two proofs give for it: the list of the lines, and the tree of the questions. */
export default function AskFirst() {
  const [t, put] = useState<Table>(eight((p, q, r) => !!(p && q) || (!q && !r)));
  const [o, setO] = useState(0);
  const tree = ask(t, ORDERS[o]);
  const all = ends(tree);
  const n = t.filter(Boolean).length;
  const yes = all.filter((e) => e.leaf);
  const word = (path: [number, boolean][]) => path.map(([i, v]) => (v ? NAME[i] : `¬${NAME[i]}`)).join(" ∧ ");
  const formula = yes.length ? yes.map((e) => (e.path.length > 1 && yes.length > 1 ? `(${word(e.path)})` : word(e.path)).replaceAll(" ", "\u00a0")).join(" ∨ ") : "";
  return (
    <>
      <p>Fill in a table for three letters. Press a value to change it.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.t.join() === t.join())} on={(i) => put(GIVEN[i].t)} label="A table to begin with" />
      <div style={{ overflowX: "auto" }}>
        <table className="cellgrid" style={{ margin: "12px 0", borderSpacing: 3 }}>
          <tbody>
            {NAME.map((l, i) => (
              <tr key={l}>
                <th scope="row" style={{ fontStyle: "italic" }}>
                  {l}
                </th>
                {[7, 6, 5, 4, 3, 2, 1, 0].map((k) => (
                  <td key={k}>{(k >> (2 - i)) & 1}</td>
                ))}
              </tr>
            ))}
            <tr>
              <th scope="row">value</th>
              {[7, 6, 5, 4, 3, 2, 1, 0].map((k) => (
                <td key={k}>
                  <button type="button" style={{ minWidth: "clamp(32px, 8.4vw, 40px)", padding: 0 }} data-lit={t[k] || undefined} aria-pressed={t[k]} aria-label={`p = ${k >> 2}, q = ${(k >> 1) & 1}, r = ${k & 1}`} onClick={() => put(t.map((v, i) => (i === k ? !v : v)))}>
                    {t[k] ? 1 : 0}
                  </button>
                </td>
              ))}
            </tr>
          </tbody>
        </table>
      </div>
      <Choose names={["ask for p first", "ask for q first", "ask for r first"]} at={o} on={setO} label="The first question" />
      <div className="duo duo--even">
        <svg viewBox="0 0 340 246" className="art art--square" role="img" aria-label="The questions as a tree" style={{ maxWidth: 420, margin: "0 auto" }}>
          <Tree a={tree} x={170} y={24} wide={84} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">{all.length === 1 ? "There is nothing to ask." : all.length === 8 ? "All eight ends are needed." : `${all.length} ends instead of 8 lines.`}</p>
          <p>{all.length === 1 ? `The value is always ${t[0] ? 1 : 0}.` : `By halves, and stopping where nothing is left to ask: ${formula}.`}</p>
          <p>{n === 0 ? "The list has no line with a 1, so it takes p ∧ ¬p." : `The list of the first proof joins ${n === 1 ? "one line" : `${n} lines`}, each with three letters.`}</p>
        </div>
      </div>
    </>
  );
}
