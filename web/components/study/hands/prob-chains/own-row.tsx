"use client";

import { useState } from "react";
import { Dial } from "../geo-conics/parts";
import { Choose } from "../kit";
import { chance, path, upto } from "./chains";
import "./chains.css";

const dice = (seed: number, n: number) => { const r = chance(seed); return Array.from({ length: n }, () => 1 + upto(r, 6)); };
/** A row of dice and the six walkers on it. */
export default function OwnRow() {
  const [seed, set] = useState(4);
  const [n, size] = useState(60);
  const [who, choose] = useState(0);
  const row = dice(seed, n), all = [0, 1, 2, 3, 4, 5].map((s) => path(row, s));
  const mine = new Set(all[who]), every = new Set(all[0].filter((x) => all.every((p) => p.includes(x))));
  const ends = new Set(all.map((p) => p.at(-1))).size, meet = [...every][0];
  let good = 0;
  for (let k = 0; k < 400; k++) { const r = dice(seed * 1000 + k, n); if (new Set([0, 1, 2, 3, 4, 5].map((s) => path(r, s).at(-1))).size === 1) good++; }
  return (
    <>
      <p className="ch-line">Begin with one of the first six dice.</p>
      <Choose names={["1st", "2nd", "3rd", "4th", "5th", "6th"]} at={who} on={choose} label="The first die" />
      <div className="ch-row" role="img" aria-label={`${n} dice in a row: ${row.join(" ")}. This walker reads the dice number ${all[who].map((x) => x + 1).join(", ")}.`}>
        {row.map((d, i) => <span key={i} className={`ch-die${every.has(i) ? " all" : mine.has(i) ? " on" : ""}`}>{d}</span>)}
      </div>
      <p aria-live="polite">This walker stops on die number {all[who].at(-1)! + 1}. The six walkers stop on {ends === 1 ? "one and the same die" : `${ends} different dice`}. {meet === undefined ? "No die is read by all six." : `The dark dice are read by all six, from number ${meet + 1} on.`}</p>
      <div className="ch-do"><button type="button" className="btn" onClick={() => set(seed + 1)}>Throw all dice again</button></div>
      <Dial id="ch-row-n" label={`${n} dice in the row.`} value={n} min={10} max={100} step={5} on={size} says={`${n} dice`} />
      <p aria-live="polite">In {good} of 400 other rows with {n} dice all six walkers stop on the same die.</p>
    </>
  );
}
