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
  const best = w.indexOf(top);
  const mean = w.reduce((s, v, k) => s + v * (n - 2 * k), 0);
  const X = (watch: number) => 20 + (420 * (watch + 1)) / (n + 2);
  const wide = Math.min(40, 720 / (n + 2));
  return (
    <>
      <p>
        There are <Scrub value={n} min={2} max={150} px={8} label="The number of guests" on={setN} /> guests. All pictures of dancing pairs and watching people are laid on piles, one pile for each number of people who watch.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 300" className="art art--square" role="img" aria-label={`The piles for ${n} guests. The highest has ${n - 2 * best} people watching.`}>
          <path className="axis" d="M10 270H450" />
          {w.map((v, k) =>
            v < top / 800 ? null : <rect key={k} className={k === best ? "rl-wash--b" : "rl-wash"} x={round(X(n - 2 * k) - wide / 2)} y={round(270 - (235 * v) / top)} width={round(wide)} height={round((235 * v) / top)} />,
          )}
          <path className="rl-dash" d={`M${round(X(Math.sqrt(n)))} 20V270`} />
          <circle className="rl-dot" cx={round(X(mean))} cy="270" r="6" />
        </svg>
        <Said tall="13em">
          <p className="big">
            On the average {dec(mean, 2)} people watch.
          </p>
          <p>
            That is the dot on the line, and √{n} = {dec(Math.sqrt(n), 2)} is the dashed line. On the left nobody watches, on the right all do.
          </p>
          <p>
            The highest pile has {n - 2 * best} watching. It holds {dec(100 * top, 0)} per cent of all pictures.
          </p>
          <p>Double the number of guests. By which factor do the watchers grow?</p>
        </Said>
      </div>
    </>
  );
}
