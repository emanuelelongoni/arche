"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { partial, two } from "./values";
import "./values.css";

const Z = [2, -2, 3, -1];
const [L, W, M, U] = [70, 110, 190, 24];
const whole = (v: number) => dec(v, Math.abs(v - Math.round(v)) < 1e-9 ? 0 : 2);

/** The reader looks for two weights that bring one divergent series to rest. */
export default function MadeToMeasure() {
  const [i, setI] = useState(0);
  const [s, set] = useState(6);
  const [z, p] = [Z[i], s / 6];
  const goal = 1 / (1 - z);
  const ys = Array.from({ length: 8 }, (_, n) => two(z, p, n));
  const still = ys.every((y) => Math.abs(y - goal) < 1e-9);
  const out = ys.findIndex((y) => Math.abs(y) > 7);
  const Y = (v: number) => M - clamp(v, -7.9, 7.9) * U;
  return (
    <>
      <p>
        Tailor your own. Each new number is <Scrub value={s} min={-6} max={15} px={18} label="The first weight, in sixths" show={(v) => dec(v / 6, v % 6 ? 2 : 0)} on={set} /> times a partial sum and {whole(1 - p)} times the next one.
      </p>
      <Choose names={["1 + 2 + 4 + ⋯", "1 − 2 + 4 − ⋯", "1 + 3 + 9 + ⋯", "1 − 1 + 1 − ⋯"]} at={i} on={setI} label="The series" />
      <svg viewBox="0 0 960 380" className="art" role="img" aria-label="The new numbers, one after the other">
        <path className="axis" d={`M${L - 30} ${M}H930`} />
        <path className="goal" d={`M${L - 30} ${Y(goal)}H930`} />
        <path className="hop hop-a" d={`M${ys.slice(0, out < 0 ? 8 : out + 1).map((y, n) => `${L + n * W} ${Y(y)}`).join("L")}`} />
        {ys.map((y, n) => (Math.abs(y) <= 7 ? <circle key={n} className="dot-a" cx={L + n * W} cy={Y(y)} r={7} /> : null))}
        <text x={L - 42} y={M + 6} textAnchor="end">0</text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.5em" } as React.CSSProperties}>
        <p>The partial sums are {[0, 1, 2, 3].map((n) => whole(partial(z, n))).join(", ")}, … The new numbers are {ys.slice(0, 4).map(whole).join(", ")}, …</p>
        <p className="big">{still ? `Always ${dec(goal, Number.isInteger(goal) ? 0 : 3)}, the number that the rules want.` : z === -1 ? "They go to and fro." : "They run away."}</p>
        <p>{still ? "Try the same weights on another series. They fit only this one." : "The dark line is the number that the rules want. Whatever weights you choose here, every limit that is already there stays the same."}</p>
      </div>
    </>
  );
}
