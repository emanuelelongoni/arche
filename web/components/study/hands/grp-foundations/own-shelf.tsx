"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { upTo } from "./groups";
import { Chips } from "./parts";
import { and, count } from "./said";
import { factorial, linked, reached, type Swap } from "./shelf";
import "./own-shelf.css";

const pairs = (n: number) => upTo(n).flatMap((d) => upTo(n - d - 1).map((i): Swap => [i, i + d + 1]));
const GIVEN: { name: string; swaps: (n: number) => Swap[] }[] = [
  { name: "neighbours", swaps: (n) => pairs(n).filter(([i, j]) => j === i + 1) },
  { name: "always with the first place", swaps: (n) => pairs(n).filter(([i]) => i === 0) },
  { name: "every two places", swaps: pairs },
  { name: "neighbours, but one is missing", swaps: (n) => pairs(n).filter(([i, j]) => j === i + 1 && i !== 1) },
];
const W = 520;

/** Books on a shelf. The reader says which places may be exchanged, and sees how many arrangements can be reached. */
export default function OwnShelf() {
  const [{ n, swaps }, put] = useState({ n: 5, swaps: GIVEN[0].swaps(5) });
  const all = pairs(n);
  const has = ([i, j]: Swap) => swaps.some(([a, b]) => a === i && b === j);
  const same = (o: Swap[]) => o.length === swaps.length && o.every(has);
  const groups = linked(n, swaps);
  const { count: got, far } = reached(n, swaps);
  const step = W / 6;
  const x = (i: number) => W / 2 + (i - (n - 1) / 2) * step;
  const LOW = 176;
  const places = groups.map((h) => (h.length === 1 ? `the book in place ${h[0] + 1} never moves` : `places ${and(h.map((i) => i + 1))} exchange their books among themselves`));
  return (
    <>
      <p>
        <Scrub value={n} min={2} max={6} px={26} label="Number of books" on={(m) => put({ n: m, swaps: (GIVEN.find((g) => same(g.swaps(n)))?.swaps ?? GIVEN[0].swaps)(m) })} /> books. Which two places may be exchanged? Touch a pair to allow it or to forbid it.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.swaps(n)))} on={(i) => put({ n, swaps: GIVEN[i].swaps(n) })} label="Exchanges to begin with" />
      <Chips names={all.map(([i, j]) => `${i + 1} ↔ ${j + 1}`)} look={(i) => (has(all[i]) ? "on" : undefined)} on={(i) => put({ n, swaps: has(all[i]) ? swaps.filter(([a, b]) => a !== all[i][0] || b !== all[i][1]) : [...swaps, all[i]] })} label="Allowed exchanges" />
      <div className="duo">
        <svg viewBox={`0 0 ${W} 262`} className="art art--square shelf" role="img" aria-label={`Allowed: ${swaps.map(([i, j]) => `${i + 1} with ${j + 1}`).join(", ") || "nothing"}`}>
          {swaps.map(([i, j]) => (
            <path key={`${i},${j}`} className="shelf__arc" d={`M${x(i)} ${LOW - 52}Q${(x(i) + x(j)) / 2} ${LOW - 70 - (j - i) * 44} ${x(j)} ${LOW - 52}`} />
          ))}
          {upTo(n).map((i) => {
            const part = groups.findIndex((h) => h.includes(i));
            const tall = 58 + ((i * 7) % 5) * 5;
            return (
              <g key={i}>
                <rect x={x(i) - 17} y={LOW + 36 - tall} width={34} height={tall} rx={3} className="shelf__book" data-part={groups[part].length === 1 ? "alone" : part % 3} />
                <text x={x(i)} y={LOW + 24} className="shelf__name">
                  {"ABCDEF"[i]}
                </text>
                <text x={x(i)} y={LOW + 62} className="sym">
                  {i + 1}
                </text>
              </g>
            );
          })}
          <path className="shelf__board" d={`M20 ${LOW + 38}H${W - 20}`} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{got === factorial(n) ? `All ${got} arrangements are reached.` : `Only ${got} of the ${factorial(n)} arrangements ${got === 1 ? "is" : "are"} reached.`}</p>
          <p>
            {got === factorial(n)
              ? `A chain of allowed exchanges joins any two places. The arrangement that is furthest away needs ${count(far, "exchange")}.`
              : swaps.length === 0
                ? "Nothing may be exchanged, and the books stay where they are. The empty word remains."
                : `${places.map((p, i) => (i ? p : p[0].toUpperCase() + p.slice(1))).join(", and ")}. So there are ${groups.map((h) => factorial(h.length)).join(" · ")} = ${got}.`}
          </p>
          {got === factorial(n) && swaps.length >= n && <p>Which pair could you forbid without losing anything?</p>}
          {got === factorial(n) && swaps.length < n && n > 2 && <p>Forbid any one of them, and see what is lost.</p>}
        </div>
      </div>
    </>
  );
}
