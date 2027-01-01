"use client";

import { useState, type CSSProperties } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { perron, ratios, shares, times } from "./positive";
import "./positive.css";

const START = [[1, 4, 1], [2, 1, 3], [1, 2, 2]];
const show = (v: number) => (Number.isInteger(v * 2) ? dec(v, Number.isInteger(v) ? 0 : 1) : `≈${dec(v, 2)}`);
const down = (v: number) => dec(Math.floor(v * 100 + 1e-7) / 100, 2);
const up = (v: number) => dec(Math.ceil(v * 100 - 1e-7) / 100, 2);
/** A table with positive entries and a guess: the three ratios enclose the growth. */
export default function OwnGuess() {
  const [m, set] = useState(START);
  const [x, guess] = useState<number[]>([1, 1, 1]);
  const r = ratios(m, x), rho = perron(m), top = 28 * Math.ceil(Math.max(...r) / 28 - 1e-9), at = (v: number) => (20 + (v / top) * 380).toFixed(1);
  const [lo, hi] = [Math.min(...r), Math.max(...r)];
  const step = () => { const s = shares(times(m, x)); const big = Math.max(...s); guess(s.map((v) => (v / big) * 10)); };
  return (
    <>
      <p>On the left is a table of growth, on the right your guess. Pull all numbers. After a step the guess is shown rounded to two decimals, with the sign ≈. The ratios and the bounds are calculated from the numbers that are not rounded.</p>
      <div className="table-of" style={{ "--n": 5 } as CSSProperties}>
        {m.flatMap((row, i) => [
          ...row.map((a, j) => <Scrub key={`${i}${j}`} value={a} min={1} max={9} label={`row ${i + 1}, column ${j + 1}`} on={(v) => set(m.map((q, k) => (k === i ? q.map((b, l) => (l === j ? v : b)) : q)))} />),
          <span key={`s${i}`} />,
          <Scrub key={`x${i}`} value={x[i]} min={1} max={10} step={0.5} show={show} label={`guess, coordinate ${i + 1}`} on={(v) => guess(x.map((b, l) => (l === i ? v : b)))} />,
        ])}
      </div>
      <svg viewBox="0 0 420 96" className="art" role="img" aria-label={`The ratios, about ${r.map((v) => dec(v, 2)).join(", ")} on a line from 0 to ${top}`}>
        <rect className="pos-soft" x={at(lo)} y={28} width={Math.max(0, Number(at(hi)) - Number(at(lo))).toFixed(1)} height={24} />
        <path className="pos-axis" d="M20 40H400" />
        {[0, 1, 2, 3, 4].map((q) => (q * top) / 4).map((v) => <g key={v}><path className="pos-axis" d={`M${at(v)} 36V44`} /><text className="pos-text pos-text--wide" x={at(v)} y={76}>{v}</text></g>)}
        <path className="pos-b" d={`M${at(rho)} 18V62`} />
        {r.map((v, i) => <circle key={i} className="pos-fill-a" cx={at(v)} cy={40} r={6} />)}
      </svg>
      <div aria-live="polite">
        <p>After one step the three coordinates are multiplied by about {r.map((v) => dec(v, 2)).join(", ")}. So the growth lies between {down(lo)} and {up(hi)}. The brown line is at about {dec(rho, 4)}.</p>
        <p><button type="button" className="btn" onClick={step}>Take the result of the step, shrunk or stretched so that its greatest number is 10, as the next guess</button></p>
      </div>
    </>
  );
}
