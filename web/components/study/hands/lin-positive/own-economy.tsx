"use client";

import { useState, type CSSProperties } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { orbit, sum } from "./positive";
import "./positive.css";

const K = 12, NAME = ["steel", "coal"];
/** An economy with two goods: what is needed for the demand, for that, for that, … */
export default function OwnEconomy() {
  const [m, set] = useState([[0.1, 0.2], [0.6, 0.2]]);
  const [d, want] = useState([1, 0]);
  const rounds = orbit(m, d, K);
  const [a, b, c, e] = m.flat();
  // the greater one of the two eigenvalues, which are real because no entry is negative
  const rho = (a + e + Math.sqrt((a - e) ** 2 + 4 * b * c)) / 2;
  const ok = rho < 1 - 1e-9;
  // all numbers are whole tenths: with whole numbers equal amounts are also shown as equal, a half is rounded up
  const [A, B, C, E, S, T] = [a, b, c, e, ...d].map((v) => Math.round(10 * v)), den = (10 - A) * (10 - E) - B * C;
  const x = ok ? [(10 - E) * S + B * T, C * S + (10 - A) * T].map((v) => Math.floor((200 * v + den) / (2 * den)) / 100) : null;
  const tall = Math.max(1, ...rounds.map(sum));
  const scrub = (v: number, max: number, label: string, on: (v: number) => void) => <Scrub value={v} min={0} max={max} step={0.1} show={(n) => dec(n, 1)} label={label} on={(n) => on(Math.round(n * 10) / 10)} />;
  return (
    <>
      <p>Pull the tonnes that are used up, and the demand.</p>
      <div className="table-of" style={{ "--n": 4 } as CSSProperties}>
        <span /><span className="head">per t of steel</span><span className="head">per t of coal</span><span className="head">demand</span>
        {m.flatMap((r, i) => [<span key={`h${i}`} className="head">{NAME[i]}</span>, ...r.map((v, j) => <span key={`${i}${j}`}>{scrub(v, 1.5, `${NAME[i]} for a tonne of ${NAME[j]}`, (n) => set(m.map((q, k) => (k === i ? q.map((w, l) => (l === j ? n : w)) : q))))}</span>), <span key={`d${i}`}>{scrub(d[i], 5, `demand for ${NAME[i]}`, (n) => want(d.map((w, l) => (l === i ? n : w))))}</span>])}
      </div>
      <svg viewBox="0 0 420 190" className="art" role="img" aria-label="The amounts in the rounds, steel in green and coal in brown">
        <path className="pos-axis" d="M14 164H410" />
        {rounds.map((v, k) => { const [s, t] = v.map((w) => (w / tall) * 140); return <g key={k}><rect className="pos-fill-a" x={18 + k * 30} y={(164 - s).toFixed(1)} width={12} height={s.toFixed(1)} /><rect className="pos-fill-b" x={31 + k * 30} y={(164 - t).toFixed(1)} width={12} height={t.toFixed(1)} /><text className="pos-text pos-text--wide" x={30 + k * 30} y={184}>{k}</text></g>; })}
      </svg>
      <div aria-live="polite">
        <p>Round 0 is the demand, round 1 is what is needed for it, round 2 is what is needed for round 1, and so on. Steel is green, coal is brown.</p>
        <p>The greatest eigenvalue of the table is about {dec(rho, 3)}. {x ? `It is less than 1, so every demand can be met. Rounded to two decimals, ${dec(x[0], 2)} t of steel and ${dec(x[1], 2)} t of coal must be made altogether.` : "It is not less than 1, so not every demand can be met."}</p>
      </div>
    </>
  );
}
