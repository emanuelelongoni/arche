"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { way, type Prime } from "./squares";
import "./squares.css";

const [five, thirteen] = [(often: number): Prime => ({ p: 5, of: [2, 1], often }), (often: number): Prime => ({ p: 13, of: [3, 2], often })];
const CASES = [
  { n: 65, primes: [five(1), thirteen(1)] },
  { n: 325, primes: [five(2), thirteen(1)] },
  { n: 845, primes: [five(1), thirteen(2)] },
];
const TURNS = ["1", "i", "−1", "−i"];
const say = ([a, b]: number[]) => `(${a}, ${b})`.replaceAll("-", "−");

/** Switches for the factors of z, and the points of the circle that they reach. */
export default function Ways() {
  const [c, choose] = useState(1);
  const { n, primes } = CASES[c];
  const [s, setS] = useState([2, 1]);
  const [turn, setTurn] = useState(0);
  const [seen, setSeen] = useState<string[]>([say(way(primes, [2, 1], 0))]);
  const go = (i: number, t: number[], q: number, fresh = false) => {
    const w = say(way(CASES[i].primes, t, q));
    (choose(i), setS(t), setTurn(q), setSeen(fresh ? [w] : seen.includes(w) ? seen : [...seen, w]));
  };
  const all = primes.reduce((r, { often }) => r * (often + 1), 4);
  const z = way(primes, s, turn);
  const r = Math.sqrt(n);
  const u = 118 / r;
  const size = Math.floor(r);
  return (
    <>
      <Choose names={CASES.map((v) => String(v.n))} at={c} on={(i) => go(i, CASES[i].primes.map((v) => v.often), 0, true)} label="The number" />
      <div className="duo">
        <svg viewBox="-125 -125 250 250" className="art sq__small" role="img" aria-label={`The circle with the radius √${n}. Point ${say(z)}`}>
          {Array.from({ length: 2 * size + 1 }, (_, i) => (i - size) * u).map((v) => (
            <path key={v} d={`M${v} -120V120M-120 ${v}H120`} className="sq__net" />
          ))}
          <circle r={118} className="sq__ring" />
          {seen.map((w) => {
            const [x, y] = w.replaceAll("−", "-").slice(1, -1).split(", ").map(Number);
            return <circle key={w} cx={x * u} cy={-y * u} r={4.5} className="sq__seen" />;
          })}
          <path d={`M0 0L${z[0] * u} ${-z[1] * u}`} className="sq__ray" />
          <circle cx={z[0] * u} cy={-z[1] * u} r={6.5} className="sq__now" />
        </svg>
        <div className="duo__say" style={{ "--say": "15em" } as React.CSSProperties}>
          {primes.map(({ p, of, often }, i) => (
            <div key={p}>
              <p className="sq__head">
                Factors {of[0]} + {of[1] === 1 ? "" : of[1]}i in z, out of {often}
              </p>
              <Choose names={Array.from({ length: often + 1 }, (_, k) => String(k))} at={s[i]} on={(k) => go(c, s.map((v, j) => (j === i ? k : v)), turn)} label={`Factors ${of[0]} + ${of[1]}i`} />
            </div>
          ))}
          <p className="sq__head">Turn by the factor</p>
          <Choose names={TURNS} at={turn} on={(q) => go(c, s, q)} label="Turn by the factor" />
          <p aria-live="polite">
            z = {say(z)}. You have reached {seen.length} of {all} points.
          </p>
        </div>
      </div>
    </>
  );
}
