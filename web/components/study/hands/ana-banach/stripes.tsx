"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { piled, white } from "./near";

const X = (t: number) => 10 + 440 * t;

/** The painter's wall today, what an instrument reports, and the average of all days so far. */
export default function Stripes() {
  const [n, setN] = useState(2);
  const [a, setA] = useState(30);
  const [w, setW] = useState(50);
  const from = Math.min(a, 100 - w);
  const share = white(n, from / 100, (from + w) / 100);
  const pile = piled(n);
  const wide = 440 / 2 ** n;
  const says = `${Math.abs(1e4 * share - Math.round(1e4 * share)) < 1e-6 ? "" : "about "}${dec(share, 4)}`;
  return (
    <>
      <p>
        Day <Scrub value={n} min={1} max={9} px={24} label="The day" on={setN} />. The instrument looks at <Scrub value={w} min={5} max={100} px={5} label="The width of the instrument in per cent" on={setW} /> per cent of the wall and begins at <Scrub value={from} min={0} max={100 - w} px={5} label="Where the instrument begins in per cent" on={setA} /> per cent.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 250" className="art art--square" role="img" aria-label={`On day ${n} the instrument reports ${says}.`}>
          <text className="rl-left" x="10" y="18">today</text>
          {pile.map((_, i) => (i % 2 ? null : <rect key={i} className="rl-dot--ink" x={round(X(0) + i * wide)} y="30" width={round(wide)} height="76" />))}
          <path className="axis" d="M10 30H450V106H10Z" />
          <rect x={X(from / 100)} y="24" width={4.4 * w} height="88" style={{ fill: "none", stroke: "var(--other)", strokeWidth: 3 }} />
          <text className="rl-left" x="10" y="148">average of all days so far</text>
          {pile.map((v, i) => (
            <rect key={i} className="rl-dot--ink" style={{ fillOpacity: 1 - v }} x={round(X(0) + i * wide)} y="160" width={round(wide)} height="76" />
          ))}
          <path className="axis" d="M10 160H450V236H10Z" />
        </svg>
        <Said tall="14em">
          <p className="big">The instrument reports {says}.</p>
          <p>
            It divides the amount of white in its window by the width of the window. So a grey wall would give 0.5. {2 ** -n / (w / 100) >= 0.5 ? "One stripe divided by the width of the instrument is here 0.5 or more. This estimate says nothing new, since the error is never more than 0.5." : `The error is at most one stripe divided by the width of the instrument. Rounded up, this is ${dec(Math.ceil(1e4 * (2 ** -n / (w / 100)) - 1e-6) / 1e4, 4)}.`}
          </p>
          <p>
            Today&apos;s wall has the distance 0.5 from the grey one, as on every day. The average of all days so far has the distance 1 / (2√{n}){[1, 4].includes(n) ? " =" : ", about"} {dec(1 / (2 * Math.sqrt(n)), 3)}.
          </p>
          <p>Which of the two walls would you call almost grey?</p>
        </Said>
      </div>
    </>
  );
}
