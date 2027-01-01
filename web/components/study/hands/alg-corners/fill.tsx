"use client";

import { useState, type CSSProperties } from "react";
import { closePairs, missing, mod, type Pair } from "./laws";
import "../grp-solvable/solvable.css";
import "./corners.css";

const WORLDS = [
  { name: "Clocks with 4 and 6 hours", m: 4, n: 6, rule: (a: Pair, b: Pair, c: Pair): Pair[] => [[mod(a[0] - b[0] + c[0], 4), mod(a[1] - b[1] + c[1], 6)]], start: [[0, 0], [1, 1]] as Pair[] },
  { name: "Clocks with 6 and 6 hours", m: 6, n: 6, rule: (a: Pair, b: Pair, c: Pair): Pair[] => [[mod(a[0] - b[0] + c[0], 6), mod(a[1] - b[1] + c[1], 6)]], start: [[0, 0], [2, 3]] as Pair[] },
  { name: "Smaller and larger", m: 4, n: 4, rule: (a: Pair, b: Pair): Pair[] => [[Math.min(a[0], b[0]), Math.min(a[1], b[1])], [Math.max(a[0], b[0]), Math.max(a[1], b[1])]], start: [[0, 0], [0, 1], [1, 1]] as Pair[] },
];
const upTo = (n: number) => Array.from({ length: n }, (_, i) => i);

/** Pairs of one's own, and all that the operations make of them. */
export default function Fill() {
  const [w, world] = useState(0);
  const [mine, choose] = useState<Pair[]>(WORLDS[0].start);
  const [sorted, sort] = useState(false);
  const { m, n, rule } = WORLDS[w];
  const all = closePairs(mine, rule);
  const has = (a: number, b: number) => all.some((p) => p[0] === a && p[1] === b);
  const gap = missing(all);
  const look = (list: number[], key: (i: number) => string) => (sorted ? [...list].sort((i, j) => key(j).localeCompare(key(i)) || i - j) : list);
  const rows = look(upTo(m), (a) => upTo(n).map((b) => +has(a, b)).join(""));
  const columns = look(upTo(n), (b) => upTo(m).map((a) => +has(a, b)).join(""));
  const blocks = new Set(upTo(m).map((a) => upTo(n).filter((b) => has(a, b)).join()).filter(Boolean)).size;
  return (
    <div className="duo">
      <div>
        <div className="gs-list" role="group" aria-label="The operations">
          {WORLDS.map((v, i) => (
            <button
              key={v.name}
              type="button"
              aria-pressed={i === w}
              onClick={() => {
                world(i);
                choose(v.start);
              }}
            >
              {v.name}
            </button>
          ))}
        </div>
        <div className="ac-grid" role="group" aria-label="The pairs" style={{ "--n": n } as CSSProperties}>
          <span />
          {columns.map((b) => (
            <span key={b}>{b}</span>
          ))}
          {rows.flatMap((a) => [
            <span key={`r${a}`}>{a}</span>,
            ...columns.map((b) => {
              const own = mine.some((p) => p[0] === a && p[1] === b);
              return (
                <button
                  key={`${a}-${b}`}
                  type="button"
                  aria-label={`Pair ${a}, ${b}${has(a, b) && !own ? ", made" : ""}`}
                  aria-pressed={own}
                  data-in={has(a, b) || undefined}
                  data-miss={(gap?.fourth[0] === a && gap.fourth[1] === b) || undefined}
                  onClick={() => choose(own ? mine.filter((p) => p[0] !== a || p[1] !== b) : [...mine, [a, b]])}
                />
              );
            }),
          ])}
        </div>
      </div>
      <div className="duo__say" aria-live="polite">
        <p>
          {w < 2 ? "Dark are your pairs. Light are those that x − y + z makes from them, in both places at once." : "Dark are your pairs. Light are those that one gets by taking the smaller or the larger, in both places at once."}
        </p>
        <div className="gs-list">
          <button type="button" aria-pressed={sorted} onClick={() => sort(!sorted)}>
            Sort rows and columns
          </button>
        </div>
        <p className="big">{!all.length ? "Choose a pair." : gap ? `The corner (${gap.fourth.join(", ")}) is missing.` : `${all.length} pair${all.length === 1 ? "" : "s"}, and no corner is missing.`}</p>
        {all.length > 0 && <p>{gap ? `Look at ${gap.corners.map((p) => `(${p.join(", ")})`).join(", ")}.` : blocks === 1 ? "They form one full block." : `They form ${blocks} full blocks.`}</p>}
      </div>
    </div>
  );
}
