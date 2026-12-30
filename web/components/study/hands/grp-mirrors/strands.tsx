"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { pull, strands, wrong } from "./strands.ts";
import "./mirrors.css";

const N = 5;
const MOST = 12;
const FIRST = [[1, 2, 3, 1, 2, 3], [2, 1, 3, 2, 3, 1, 4, 3], [1, 2, 3, 4, 1, 2, 3, 1, 2, 1]];

/** Five strands and their crossings. Two strands that cross twice can be pulled apart. */
export default function Strands() {
  const [n, go] = useState(0);
  const [word, set] = useState(FIRST[0]);
  const { rows, pairs } = strands(word, N);
  const two = pull(pairs);
  const [a, b] = two ? pairs[two[0]].split(",").map(Number) : [-1, -1];
  const h = 260 / Math.max(6, word.length);
  const at = (s: number, i: number) => [40 + 55 * rows[i].indexOf(s), 22 + h * i];
  const line = (s: number) => rows.slice(1).reduce((d, _, i) => {
    const [x, y] = at(s, i), [u, v] = at(s, i + 1);
    return `${d}C${x} ${y + h / 2} ${u} ${v - h / 2} ${u} ${v}`;
  }, `M${at(s, 0).join(" ")}`);
  const end = rows[rows.length - 1];
  return (
    <>
      <Choose names={["Six crossings", "Eight crossings", "All turned round"]} at={n} on={(i) => (go(i), set(FIRST[i]))} label="Which strands" />
      <div className="duo">
        <svg viewBox="0 0 300 310" className="art strands" role="img" aria-label={`Five strands with the crossings ${word.join(", ") || "none"}. Below they stand in the order ${end.map((s) => s + 1).join(", ")}`}>
          {rows[0].map((s) => <path key={s} className={s === a || s === b ? "strands__line strands__line--two" : "strands__line"} d={line(s)} />)}
          {rows[0].map((s) => <text key={s} x={at(s, 0)[0]} y={15}>{s + 1}</text>)}
          {rows[0].map((s) => <text key={s} x={at(s, word.length)[0]} y={at(s, word.length)[1] + 18}>{s + 1}</text>)}
        </svg>
        <div>
          <p className="wordline">{word.length ? word.map((k, i) => <span key={i} className={two?.includes(i) ? "letter letter--twice" : "letter"}>{k}</span>) : <i>no crossing</i>}</p>
          <div className="choose" role="group" aria-label="One more crossing">
            {[1, 2, 3, 4].map((k) => <button key={k} type="button" disabled={word.length >= MOST} onClick={() => set([...word, k])}>Cross at {k}</button>)}
          </div>
          <div className="choose">
            <button type="button" disabled={!two} onClick={() => two && set(word.filter((_, i) => !two.includes(i)))}>Pull apart</button>
            <button type="button" disabled={!word.length} onClick={() => set([])}>No crossing</button>
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
            <p>{word.length} {word.length === 1 ? "crossing" : "crossings"}. {wrong(end)} {wrong(end) === 1 ? "pair stands" : "pairs stand"} in the wrong order below.</p>
            {two ? <p>The strands {a + 1} and {b + 1} cross more than once. If you pull them apart, the two marked crossings disappear, and below nothing changes.</p> : <p>No two strands cross more than once. With fewer crossings one cannot get this order.</p>}
          </div>
        </div>
      </div>
    </>
  );
}
