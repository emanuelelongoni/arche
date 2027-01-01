"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { climb } from "./squares";
import { own } from "./own";
import "./squares.css";

const GIVEN = [207, 231, 465];
const W = 320;

/** The paper looks for a crossing in one column only. The reader chooses the column and sees at which chance it hits. */
export default function Column() {
  const mine = own.use().m;
  const [m, setM] = useState(GIVEN[0]);
  // A chosen diameter stays in the list while the reader plays on with another one.
  const all = [...new Set([...GIVEN, m, ...(mine && mine >= 21 && mine <= 4389 ? [mine] : [])])];
  const h = (m - 1) / 2;
  const first = (v: number) => Math.round(0.35 * v);
  const [x, setX] = useState(first(GIVEN[0]));
  const [seen, setSeen] = useState([x, x]);
  const go = (v: number) => {
    setSeen(([a, b]) => [Math.min(a, v), Math.max(b, v)]);
    setX(v);
  };
  const take = (v: number) => {
    setM(v);
    setX(first(v));
    setSeen([first(v), first(v)]);
  };
  const before = (c: number) => (climb(m, c).t - 3) / 4;
  const chances = (n: number) => `${n || "no"} ${n === 1 ? "chance" : "chances"}`;
  const u = W / h;
  const { y, t } = climb(m, x);
  let best = seen[0];
  let bars = "";
  for (let c = seen[0]; c <= seen[1]; c++) {
    if (before(c) <= before(best)) best = c;
    bars += `M${(c * u).toFixed(1)} 26v${((before(c) / m) * 110).toFixed(1)}`;
  }
  const r = (m / 2) * u;
  return (
    <div className="duo">
      <svg viewBox={`-6 ${-r - 6} ${r + 14} ${r + 146}`} className="art sq__small" role="img" aria-label={`A quarter of the circle with the diameter ${m}, and the column ${x}`}>
        <path d={`M0 ${-r}A${r} ${r} 0 0 1 ${r} 0L0 0Z`} className="sq__disc" />
        <path d={`M${x * u} 0V${-y * u}`} className="sq__ray" />
        <circle cx={x * u} cy={-y * u} r={4.4} className="sq__now" />
        <path d={bars} className="sq__drop" style={{ strokeWidth: Math.max(0.7, u * 0.7) }} />
        <path d={`M${x * u} 26v${(before(x) / m) * 110}`} className="sq__mark" style={{ strokeWidth: 2.4 }} />
      </svg>
      <div className="duo__say" style={{ "--say": "20em" } as React.CSSProperties}>
        <p>Diameter of the circle:</p>
        <Choose names={all.map((v) => (v === mine && !GIVEN.includes(v) ? `${v}, yours` : v))} at={all.indexOf(m)} on={(i) => take(all[i])} label="Diameter of the circle" />
        <p>Choose a column, and go up in it:</p>
        <input type="range" min={0} max={h} value={x} onChange={(e) => go(+e.target.value)} aria-label="Column" aria-valuetext={`column ${x}`} className="sq__open" />
        <p aria-live="polite">
          In the column <b>{x}</b> the first crossing outside has the height {y}. There the paper hits at {t}, after <b>{chances(before(x))}</b>.
        </p>
        <p>
          {seen[0] === seen[1] ? "Is there a column in which it hits sooner?" : `The best column between those that you have tried is ${best}, with ${chances(before(best))} before the hit. `}
          {best !== x && (
            <button type="button" className="sq__to" onClick={() => go(best)}>
              go there
            </button>
          )}
        </p>
        <p className="sq__note">Below the quarter circle: the number of chances before the hit, for all columns between those that you have tried.</p>
      </div>
    </div>
  );
}
