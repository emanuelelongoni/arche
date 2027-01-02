"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { cyclesOf, fromTwo, mod, turn } from "./radical";
import "../fld-between/between.css";

const PRIMES = [5, 7];

/** Roots on a wheel. The reader says where the roots 0 and 1 go, and all the others follow. */
export default function Wheel() {
  const [i, choose] = useState(0);
  const [to, set] = useState([2, 3]);
  const p = PRIMES[i];
  const { a, b } = fromTwo(to[0], to[1], p);
  const map = (k: number) => mod(a * k + b, p);
  const at = (k: number) => {
    const [x, y] = turn((360 * k) / p);
    return [120 + 88 * x, 120 - 88 * y];
  };
  const round = cyclesOf(map, p);
  const still = round.filter((c) => c.length === 1).length;
  const put = (j: number, v: number) => set(to.map((w, k) => (k === j ? v : w === v ? to[j] : w)));
  return (
    <>
      <Choose names={PRIMES.map((q) => `${q} roots`)} at={i} on={(j) => (choose(j), set([2, 3]))} label="How many roots" />
      <div className="duo">
        <svg viewBox="0 0 240 240" className="art" style={{ maxWidth: 320 }} role="img" aria-label={`Root k goes to root ${a}k + ${b}, modulo ${p}`}>
          <circle cx={120} cy={120} r={88} className="btw__line" />
          {Array.from({ length: p }, (_, k) => {
            const v = map(k);
            if (v === k) return null;
            const [[x, y], [u, w]] = [at(k), at(v)];
            const [mx, my] = [(x + u) / 2 + (w - y) * 0.13, (y + w) / 2 - (u - x) * 0.13];
            const d = Math.hypot(u - mx, w - my);
            const [ex, ey] = [(u - mx) / d, (w - my) / d];
            const [hx, hy] = [u - 17 * ex, w - 17 * ey];
            return <path key={k} d={`M${x} ${y}Q${mx} ${my} ${hx} ${hy}M${hx - 8 * ex - 5 * ey} ${hy - 8 * ey + 5 * ex}L${hx} ${hy}L${hx - 8 * ex + 5 * ey} ${hy - 8 * ey - 5 * ex}`} className="btw__arrow" />;
          })}
          {Array.from({ length: p }, (_, k) => (
            <g key={k}>
              <circle cx={at(k)[0]} cy={at(k)[1]} r={14} className={k < 2 ? "btw__node btw__node--on" : "btw__node"} />
              <text x={at(k)[0]} y={at(k)[1] + 5} className={k < 2 ? "btw__name btw__name--on" : "btw__name"}>{k}</text>
            </g>
          ))}
        </svg>
        <div className="duo__say">
          {[0, 1].map((j) => (
            <div key={j}>
              <p>Root {j} goes to</p>
              <Choose names={Array.from({ length: p }, (_, v) => String(v))} at={to[j]} on={(v) => put(j, v)} label={`The image of root ${j}`} />
            </div>
          ))}
          <div aria-live="polite">
            <p className="big"><i>k</i> ↦ {a === 1 ? "" : a}<i>k</i>{b ? ` + ${b}` : ""}</p>
            <p>{still === p ? "Every root stays." : still ? "One root stays where it is." : "No root stays where it is."} The other places followed from your two.</p>
          </div>
        </div>
      </div>
    </>
  );
}
