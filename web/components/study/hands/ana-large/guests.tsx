"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { pairs } from "./near";

/** Of all pictures of a party, how many show how many people watching. */
export default function Guests() {
  const [n, setN] = useState(20);
  const w = pairs(n);
  const top = Math.max(...w);
  // two neighbouring piles can be equally high; other neighbours differ by more than a rounding error
  const best = w.flatMap((v, k) => (v > top * (1 - 1e-9) ? [k] : [])).reverse();
  const most = best.map((k) => n - 2 * k).join(" and ");
  const mean = w.reduce((s, v, k) => s + v * (n - 2 * k), 0);
  const X = (watch: number) => 20 + (420 * (watch + 1)) / (n + 2);
  const wide = Math.min(40, 720 / (n + 2));
  return (
    <>
      <p>
        There are <Scrub value={n} min={2} max={150} px={8} label="The number of guests" on={setN} /> guests. All pictures of dancing pairs and watching people are laid on piles, one pile for each number of people who watch.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 300" className="art art--square" role="img" aria-label={`The piles for ${n} guests. ${best.length > 1 ? "The two highest have" : "The highest has"} ${most} people watching.`}>
          <path className="axis" d={`M10 270H450M${round(X(0))} 270v12M${round(X(n))} 270v12`} />
          {w.map((v, k) =>
            v < top / 800 ? null : <rect key={k} className={best.includes(k) ? "rl-wash--b" : "rl-wash"} x={round(X(n - 2 * k) - wide / 2)} y={round(270 - (235 * v) / top)} width={round(wide)} height={round((235 * v) / top)} />,
          )}
          <path className="rl-dash" d={`M${round(X(Math.sqrt(n)))} 20V270`} />
          <circle className="rl-dot" cx={round(X(mean))} cy="270" r="6" />
        </svg>
        <Said tall="17em">
          <p className="big">
            On the average {dec(mean, 2)} people watch.
          </p>
          <p>
            That is the dot on the line, and √{n} ≈ {dec(Math.sqrt(n), 2)} is the dashed line. The two short marks below the line stand for nobody watching and for all {n}. The numbers of people who watch are all {n % 2 ? "odd" : "even"}, because the others dance in pairs. Piles lower than 1/800 of the highest are not drawn.
          </p>
          <p>
            {best.length > 1 ? "The two highest piles have" : "The highest pile has"} {most} watching. {best.length > 1 ? "Each" : "It"} holds about {dec(100 * top, 0)} per cent of all pictures.
          </p>
          <p>Begin with at most 75 guests and double the number. By which factor does the average grow? Which number does this factor come near to for larger and larger parties?</p>
        </Said>
      </div>
    </>
  );
}
