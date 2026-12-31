"use client";

import { useState, type CSSProperties } from "react";
import { Dial } from "../geo-conics/parts";
import { Choose } from "../kit";
import { power, reach, type Pattern } from "./positive";
import "./positive.css";

const N = 4;
const from = (arrows: string): Pattern => Array.from({ length: N }, (_, i) => Array.from({ length: N }, (_, j) => arrows.split(" ").includes(`${j + 1}${i + 1}`)));
const START: [string, Pattern][] = [["one round", from("12 23 34 41")], ["a round and a short cut", from("12 23 34 41 42")], ["three rounds of two", from("12 21 23 32 34 43")], ["no way back", from("12 21 23 34 43")]];
const AT = [[110, 90], [310, 90], [310, 290], [110, 290]];
function arrow(j: number, i: number) {
  const [a, b] = [AT[j], AT[i]];
  if (i === j) { const s = b[1] < 190 ? -1 : 1; return `M${a[0] - 12} ${a[1] + 18 * s}C${a[0] - 40} ${a[1] + 74 * s} ${a[0] + 40} ${a[1] + 74 * s} ${a[0] + 12} ${a[1] + 21 * s}`; }
  const d = Math.hypot(b[0] - a[0], b[1] - a[1]), u = [(b[0] - a[0]) / d, (b[1] - a[1]) / d], n = [-u[1] * 9, u[0] * 9];
  const p = (t: number) => `${(a[0] + u[0] * t + n[0]).toFixed(1)} ${(a[1] + u[1] * t + n[1]).toFixed(1)}`;
  return `M${p(24)}L${p(d - 24)}`;
}
/** Arrows between four places: is every place reached, with which period, and after how many steps at once? */
export default function OwnArrows() {
  const [a, set] = useState(START[0][1]);
  const [k, wait] = useState(1);
  const { all, period, first } = reach(a), b = power(a, k);
  return (
    <>
      <Choose names={START.map((s) => s[0])} at={START.findIndex((s) => String(s[1]) === String(a))} on={(i) => set(START[i][1])} label="Begin with" />
      <div className="duo duo--even">
        <div>
          <svg viewBox="0 0 420 380" className="art art--square" role="img" aria-label="Four places and the arrows between them">
            <defs><marker id="pos-head" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M0 0L10 5L0 10z" className="pos-fill-a" /></marker></defs>
            {a.flatMap((r, i) => r.map((x, j) => x && <path key={`${i}${j}`} className="pos-a" markerEnd="url(#pos-head)" d={arrow(j, i)} />))}
            {AT.map(([x, y], i) => <g key={i}><circle className="pos-soft" cx={x} cy={y} r={20} /><text className="pos-text" x={x} y={y + 6}>{i + 1}</text></g>)}
          </svg>
        </div>
        <div>
          <p className="line-of">Column: from where. Row: to where.</p>
          <div className="table-of" style={{ "--n": 5 } as CSSProperties}>
            <span />{[1, 2, 3, 4].map((j) => <span key={j} className="head">{j}</span>)}
            {a.flatMap((r, i) => [<span key={`h${i}`} className="head">{i + 1}</span>, ...r.map((x, j) => (
              <button key={`${i}${j}`} type="button" aria-pressed={x} aria-label={`arrow from ${j + 1} to ${i + 1}`} onClick={() => set(a.map((q, l) => (l === i ? q.map((y, h) => (h === j ? !y : y)) : q)))}>{x ? "+" : "0"}</button>
            ))])}
          </div>
        </div>
      </div>
      <div aria-live="polite">
        <p>{all ? `Every place can be reached from every other. The lengths of the round trips have the greatest common divisor ${period}.` : "Not every place can be reached from every other."} {first ? `From the power ${first} on, all entries are positive.` : "No power has only positive entries."}</p>
        <Dial id="arrows-k" label={`Which places are reached with exactly ${k} step${k > 1 ? "s" : ""}?`} value={k} min={1} max={12} on={wait} says={`${k}`} />
        <p>{[0, 1, 2, 3].map((j) => `From ${j + 1}: ${b.flatMap((r, i) => (r[j] ? [i + 1] : [])).join(", ") || "none"}.`).join(" ")}</p>
      </div>
    </>
  );
}
