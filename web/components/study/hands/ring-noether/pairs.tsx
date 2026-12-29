"use client";

import { useState, type CSSProperties } from "react";
import { Scrub, signed } from "../kit";
import { lattice, span } from "./ideals";
import "./noether.css";

const R = 8;
const at = (v: number) => 210 + 24 * v;
const mod = (a: number, m: number) => (m ? ((a % m) + m) % m : a);

/** Three pairs of integers, all that they generate, and two pairs that are enough. */
export default function Pairs() {
  const [p, set] = useState<[number, number][]>([
    [4, 2],
    [2, 4],
    [6, 6],
  ]);
  const { c, m, d } = lattice(p);
  const on = (x: number, y: number) => {
    if (d ? y % d : y) return false;
    const rest = x - (d ? (y / d) * m : 0);
    return c ? mod(rest, c) === 0 : rest === 0;
  };
  const show = (x: number, y: number) => `(${signed(x)}, ${signed(y)})`;
  const list = [...(d ? [show(m, d)] : []), ...(c ? [show(c, 0)] : [])];
  return (
    <div className="duo">
      <svg viewBox="0 0 420 420" className="art art--square rn-lat" role="img" aria-label={`The pairs that are generated. ${list.join(" and ") || "Only (0, 0)"} generate them.`}>
        <path className="rn-axis" d="M8 210H412M210 8V412" />
        {span((2 * R + 1) ** 2).map((i) => {
          const [x, y] = [(i % (2 * R + 1)) - R, Math.floor(i / (2 * R + 1)) - R];
          const hit = on(x, y);
          return <circle key={i} cx={at(x)} cy={at(-y)} r={hit ? 7 : 2} data-on={hit || undefined} />;
        })}
        {[...(d ? [[m, d]] : []), ...(c ? [[c, 0]] : [])].map(([x, y], i) => Math.abs(x) <= R && y <= R && <circle key={i} className="rn-gen" cx={at(x)} cy={at(-y)} r={12} />)}
      </svg>
      <div>
        {p.map((v, i) => (
          <p key={i} className="rn-eq">
            {[0, 1].map((k) => (
              <span key={k}>
                {k ? ", " : "("}
                <Scrub value={v[k]} min={-12} max={12} label={`Pair ${i + 1}, ${k ? "second" : "first"} number`} on={(n) => set(p.map((w, j) => (j === i ? (k ? [w[0], n] : [n, w[1]]) : w)))} />
                {k ? ")" : ""}
              </span>
            ))}
          </p>
        ))}
        <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as CSSProperties}>
          <p className="big">{list.length === 2 ? `${list[0]} and ${list[1]} are enough.` : list.length ? `${list[0]} alone is enough.` : "Only (0, 0) is there."}</p>
          <p>
            {d ? `The second numbers are the multiples of ${d}.` : "All second numbers are 0."} {c ? `The pairs in the middle row have the multiples of ${c} in front.` : "In the middle row there is only (0, 0)."}
          </p>
        </div>
      </div>
    </div>
  );
}
