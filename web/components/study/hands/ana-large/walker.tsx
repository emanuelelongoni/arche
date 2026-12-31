"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { type P, bump, walk } from "./near";

const KINDS: { name: string; phase: (t: number) => number; at: number[]; size: (l: number) => number | null }[] = [
  { name: "t²", phase: (t) => t * t, at: [0], size: (l) => Math.sqrt(Math.PI / l) },
  { name: "t³/3 − t", phase: (t) => t ** 3 / 3 - t, at: [-1, 1], size: (l) => 2 * bump(1) * Math.sqrt(Math.PI / l) * Math.abs(Math.cos((2 * l) / 3 - Math.PI / 4)) },
  { name: "t", phase: (t) => t, at: [], size: () => null },
];
const N = 3000;
/** Three digits that count, also for a very small number. */
const fine = (v: number) => {
  if (v >= 0.1 || v === 0) return dec(v, 3);
  if (v >= 0.001) return v.toPrecision(3);
  const [a, b] = v.toExponential(2).split("e-");
  return `${a} · 10⁻${[...b].map((d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[Number(d)]).join("")}`;
};

/** An integral of a wave, drawn as a walk. */
export default function Walker() {
  const [i, setI] = useState(0);
  const [l, setL] = useState(4);
  const { phase, at, size } = KINDS[i];
  const way = walk((t) => l * phase(t), bump, -3, 3, N);
  const [xs, ys] = [way.map((p) => p[0]), way.map((p) => p[1])];
  const [x0, x1, y0, y1] = [Math.min(...xs), Math.max(...xs), Math.min(...ys), Math.max(...ys)];
  const k = 380 / Math.max(x1 - x0, y1 - y0, 0.02);
  const put = ([x, y]: P) => `${round(230 + k * (x - (x0 + x1) / 2))} ${round(230 - k * (y - (y0 + y1) / 2))}`;
  const near = 1.2 / Math.sqrt(l);
  const end = way[N];
  const far = Math.hypot(...end);
  const say = size(l);
  const spot = (p: P) => put(p).split(" ");
  return (
    <>
      <Choose names={KINDS.map((f) => f.name)} at={i} on={setI} label="The phase" />
      <p>
        The phase is <i>λ</i> times this function, with <i>λ</i> = <Scrub value={l} min={1} max={60} px={9} label="The large number" on={setL} />. The time runs from −3 to 3, and the steps grow softly from 0 to 1 and shrink again.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={`The walk. From the start to the end it is ${fine(far)}.`}>
          <path className="rl-a" style={{ strokeWidth: 1.3 }} d={"M" + way.map(put).join("L")} />
          {at.map((c) => (
            <path key={c} className="rl-b" style={{ strokeWidth: 3.4 }} d={"M" + way.filter((_, j) => Math.abs(-3 + (6 * j) / N - c) < near).map(put).join("L")} />
          ))}
          <path className="rl-dash" d={`M${put(way[0])}L${put(end)}`} />
          <circle className="rl-dot" cx={spot(way[0])[0]} cy={spot(way[0])[1]} r="6" />
          <circle className="rl-dot--b" cx={spot(end)[0]} cy={spot(end)[1]} r="6" />
        </svg>
        <Said tall="13em">
          <p className="big">From start to end: {fine(far)}</p>
          <p>{say === null ? "The phase stands still nowhere." : `The leading part of the formula has the size ${fine(say)}.`} The whole way is {dec(way.reduce((s, _, j) => s + (6 / N) * bump(-3 + (6 * j) / N), 0), 2)} long.</p>
          <p>{at.length ? "The thick part belongs to the times closer than 1.2/√λ to a place where the phase stands still. On it the direction changes only by a bounded amount, however large λ is. The dashed line leads from the start, the green dot, to the end." : "Make λ larger. How fast does the distance become small?"}</p>
          <p>The picture is always enlarged to the same size, so read the distance from the number.</p>
        </Said>
      </div>
    </>
  );
}
