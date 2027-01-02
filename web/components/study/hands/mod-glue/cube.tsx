"use client";

import { useState } from "react";
import { middle, type Signs } from "./glue";
import "./glue.css";

const at = ([p, q, c]: Signs) => [46 + 104 * p + 52 * c, 196 - 104 * q - 40 * c];
const ALL: Signs[] = Array.from({ length: 8 }, (_, i) => [i & 1, (i >> 1) & 1, i >> 2]);
const SAYS = [<>a²</>, <>b²</>, <>[a, b]</>];

/** Two central extensions of the group of four by {1, z}, each given by three signs, and their sum as a corner of a cube. */
export default function Cube() {
  const [two, put] = useState<Signs[]>([[1, 0, 0], [0, 1, 0]]);
  const sum = two[0].map((v, i) => (v + two[1][i]) % 2) as Signs;
  const flip = (e: number, i: number) => put(two.map((s, j) => (j === e ? (s.map((v, l) => (l === i ? 1 - v : v)) as Signs) : s)));
  const [x, y] = at(sum);
  return (
    <div className="duo">
      <svg viewBox="0 0 260 224" className="mg" style={{ maxWidth: 320 }} role="img" aria-label={`The sum is the ${middle(sum)}`}>
        {ALL.flatMap((s) => s.map((v, i) => (v ? null : <path key={`${s} ${i}`} d={`M${at(s)}L${at(s.map((w, l) => (l === i ? 1 : w)) as Signs)}`} className="g" />)))}
        {ALL.map((s) => <circle key={String(s)} cx={at(s)[0]} cy={at(s)[1]} r={6} className={s[2] ? "r" : "a"} />)}
        <circle cx={x} cy={y} r={13} className="o" />
      </svg>
      <div className="duo__say">
        {two.map((s, e) => (
          <div key={e}>
            <p>{["The first extension", "The second extension"][e]}: {middle(s)}</p>
            <div className="choose" role="group" aria-label={`The signs of the ${["first", "second"][e]} extension`}>
              {s.map((v, i) => <button key={i} type="button" aria-pressed={v === 1} onClick={() => flip(e, i)}>{SAYS[i]} = {v ? "z" : "1"}</button>)}
            </div>
          </div>
        ))}
        <div aria-live="polite">
          <p>The sum: {sum.map((v, i) => <span key={i}>{i > 0 && ", "}{SAYS[i]} = {v ? "z" : "1"}</span>)}</p>
          <p className="big">{middle(sum)}</p>
        </div>
        <p>The ring marks the sum. Full dots are commutative groups.</p>
      </div>
    </div>
  );
}
