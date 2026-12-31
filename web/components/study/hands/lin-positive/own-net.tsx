"use client";

import { useState, type CSSProperties } from "react";
import { Dial } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { read, type Pattern } from "./positive";
import "./positive.css";

const N = 5, L = "ABCDE";
const from = (links: string): Pattern => Array.from({ length: N }, (_, i) => Array.from({ length: N }, (_, j) => links.split(" ").includes(L[i] + L[j])));
const START: [string, Pattern][] = [["a small net", from("AB AC BC CA DA DC ED")], ["two groups", from("AB BA BC CA DE ED")], ["a trap", from("AB BC CA AD DE ED")], ["a round", from("AB BC CD DE EA")]];
/** Five pages, links, and how the readers spread over them. */
export default function OwnNet() {
  const [a, set] = useState(START[0][1]);
  const [c, stay] = useState(85);
  const [k, wait] = useState(0);
  const [s, begin] = useState(0);
  let r = [0, 1, 2, 3, 4].map((i) => (i === s ? 1 : 0) as number), end = r.map(() => 1 / N);
  for (let i = 0; i < k; i++) r = read(a, c / 100, r);
  for (let i = 0; i < 3000; i++) end = read(a, c / 100, end);
  const off = r.reduce((s, v, i) => s + Math.abs(v - end[i]), 0);
  return (
    <>
      <Choose names={START.map((s) => s[0])} at={START.findIndex((s) => String(s[1]) === String(a))} on={(i) => { set(START[i][1]); wait(0); }} label="Begin with" />
      <div className="duo duo--even">
        <div>
          <p className="line-of">Row: the page with the link. Column: where it leads.</p>
          <div className="table-of" style={{ "--n": 6 } as CSSProperties}>
            <span />{[...L].map((x) => <span key={x} className="head">{x}</span>)}
            {a.flatMap((row, i) => [<span key={`h${i}`} className="head">{L[i]}</span>, ...row.map((x, j) => (
              <button key={`${i}${j}`} type="button" disabled={i === j} aria-pressed={x} aria-label={`link from ${L[i]} to ${L[j]}`} onClick={() => set(a.map((q, l) => (l === i ? q.map((y, h) => (h === j ? !y : y)) : q)))}>{x ? "→" : ""}</button>
            ))])}
          </div>
        </div>
        <div>
          <svg viewBox="0 0 420 260" className="art" role="img" aria-label={`Shares of the readers after ${k} steps: ${r.map((v, i) => `${L[i]} ${dec(100 * v, 1)} percent`).join(", ")}`}>
            {r.map((v, i) => (
              <g key={i}>
                <text className="pos-text" x={14} y={34 + i * 50}>{L[i]}</text>
                <rect className="pos-soft" x={40} y={16 + i * 50} width={(300 * v).toFixed(1)} height={26} />
                {c < 100 && <path className="pos-b" d={`M${(40 + 300 * end[i]).toFixed(1)} ${11 + i * 50}v36`} />}
                <text className="pos-text" x={412} y={34 + i * 50} style={{ textAnchor: "end" }}>{dec(100 * v, 1)} %</text>
              </g>
            ))}
          </svg>
        </div>
      </div>
      <p className="line-of">All readers begin at</p>
      <Choose names={[...L]} at={s} on={begin} label="All readers begin at" />
      <Dial id="net-k" label={`Steps: ${k}.`} value={k} min={0} max={40} on={wait} says={`${k} steps`} />
      <Dial id="net-c" label={`${c} percent of the readers follow a link (from a page without links they go to any page), the others open any page.`} value={c} min={0} max={100} step={5} on={stay} says={`${c} percent`} />
      <p aria-live="polite">{c < 100 ? `The brown marks show the ranking. The shares differ from it by about ${dec(off, 4)} in all. The theorem promises at most ${dec(Math.max(c > 0 ? 1 : 0, Math.ceil(2e4 * (c / 100) ** k - 1e-9)) / 1e4, 4)}, rounded up.` : "Now nobody gets bored, and nothing is promised. Watch whether the shares settle."}</p>
    </>
  );
}
