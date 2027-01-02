"use client";

import { useState, type CSSProperties } from "react";
import { mod, one } from "./perm";
import "./solvable.css";

type Map = readonly [number, number];
const then = ([a, b]: Map, [c, d]: Map): Map => [mod(a * c, 7), mod(a * d + b, 7)];
/** x ↦ a(x − c) + c, the map with factor a that fixes c. */
const about = (a: number, c: number): Map => [a, mod(c - a * c, 7)];
const name = ([a, b]: Map) => {
  const [s, t] = [a > 3 ? a - 7 : a, b > 3 ? b - 7 : b];
  return `${s === 1 ? "" : s === -1 ? "−" : s < 0 ? `−${-s}` : s}x${t ? (t > 0 ? ` + ${t}` : ` − ${-t}`) : ""}`;
};

/** A subgroup with two elements and one with three, among the 42 maps modulo 7. */
export default function Pairs() {
  const [[a, b], set] = useState([2, 5]);
  const A = [about(1, a), about(6, a)];
  const B = [about(1, b), about(2, b), about(4, b)];
  const AB = A.flatMap((s) => B.map((t) => then(s, t)));
  const has = (m: Map) => AB.some((v) => v[0] === m[0] && v[1] === m[1]);
  const out = B.flatMap((t) => A.map((s) => ({ s, t, m: then(t, s) }))).find((v) => !has(v.m));
  return (
    <div className="duo">
      <div>
        <p>The row says which number the subgroup with two elements fixes, the column which one the subgroup with three.</p>
        <div className="gs-grid" role="group" aria-label="The 49 pairs">
          <span />
          {one(7).map((j) => (
            <span key={j}>{j}</span>
          ))}
          {one(7).flatMap((i) => [
            <span key={`r${i}`}>{i}</span>,
            ...one(7).map((j) => <button key={`${i}${j}`} type="button" aria-label={`Fixed numbers ${i} and ${j}`} aria-pressed={i === a && j === b} data-on={i === j || undefined} onClick={() => set([i, j])} />),
          ])}
        </div>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "20em" } as CSSProperties}>
        <p>
          <i>A</i> consists of {A.map(name).join(" and ")}.
        </p>
        <p>
          <i>B</i> consists of {B.map(name).join(", ")}.
        </p>
        <p>
          The set <i>AB</i>, first <i>B</i>, then <i>A</i>:
        </p>
        <div className="gs-list">
          {AB.map((m, i) => (
            <span key={i}>{name(m)}</span>
          ))}
        </div>
        <p className="big">{out ? "This is no subgroup." : "This is a subgroup with six elements."}</p>
        <p>{out ? `First ${name(out.s)} and then ${name(out.t)} gives ${name(out.m)}, and this is missing.` : `It consists of all six maps that fix ${a}.`}</p>
      </div>
    </div>
  );
}
