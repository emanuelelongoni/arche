"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { Said } from "../ana-complex/plane";
import { Arrow } from "./arrow";
import { load } from "./complex";
import "./complex.css";

const RINGS = [12, 10, 7];
const BEGIN = [[0, 2, 5, 7, 10], [0, 3, 7], [0, 2, 4]];
const [W, H, R] = [400, 340, 128];
const tubes = (n: number) => (n === 1 ? "one tube" : `${n} tubes`);

/** A ring of places for equal tubes. The reader loads it, and sees the arrows to the tubes one after the other: it is balanced if their walk comes home. */
export default function Centrifuge() {
  const [ring, choose] = useState(0);
  const [loads, setLoads] = useState(BEGIN);
  const [found, find] = useState<number[][]>([[], [], []]);
  const [n, places] = [RINGS[ring], loads[ring]];
  const { ends, sum, balanced } = load(places, n);
  // Place 0 stands at the top, and one counts with the clock.
  const turned = ([x, y]: [number, number], r: number): [number, number] => [W / 2 + y * r, H / 2 - x * r];
  const dir = (k: number): [number, number] => [Math.cos((2 * Math.PI * k) / n), Math.sin((2 * Math.PI * k) / n)];
  const flip = (k: number) => {
    const next = places.includes(k) ? places.filter((p) => p !== k) : [...places, k].sort((a, b) => a - b);
    setLoads(loads.map((l, i) => (i === ring ? next : l)));
    if (load(next, n).balanced && !found[ring].includes(next.length)) find(found.map((f, i) => (i === ring ? [...f, next.length].sort((a, b) => a - b) : f)));
  };
  const span = Math.max(1.3, ...ends.map(([x, y]) => Math.hypot(x, y)));
  const way = ends.map((p) => turned(p, 145 / span));
  return (
    <>
      <p>A ring seen from above. Press a place to put a tube in or to take it out. In the second drawing the arrows from the middle to the tubes are laid one after the other.</p>
      <Choose names={RINGS.map((r) => `${r} places`)} at={ring} on={choose} label="How many places the ring has" />
      <div className="duo duo--even">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label={`A ring with ${n} places`}>
          <circle className="cx-circle" cx={W / 2} cy={H / 2} r={R} />
          {places.map((k) => (
            <Arrow key={k} from={[W / 2, H / 2]} to={turned(dir(k), R - 24)} kind="thin" />
          ))}
          {Array.from({ length: n }, (_, k) => {
            const [x, y] = turned(dir(k), R);
            return (
              <g key={k} className="cx-place" role="checkbox" tabIndex={0} aria-checked={places.includes(k)} aria-label={`Place ${k || n}`} transform={`translate(${x.toFixed(1)} ${y.toFixed(1)})`} onClick={() => flip(k)} onKeyDown={(e) => (e.key === " " || e.key === "Enter") && (e.preventDefault(), flip(k))}>
                <circle r={21} />
                <text y={6}>{k || n}</text>
              </g>
            );
          })}
        </svg>
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label={!places.length ? "There are no arrows." : balanced ? "The arrows come back to their beginning." : "The arrows do not come back to their beginning."}>
          {way.slice(1).map((p, i) => (
            <Arrow key={i} from={way[i]} to={p} tip={11} />
          ))}
          <circle className="dot-b" cx={W / 2} cy={H / 2} r={9} />
          <circle className="cx-end" cx={way[way.length - 1][0].toFixed(1)} cy={way[way.length - 1][1].toFixed(1)} r={6} />
        </svg>
      </div>
      <Said tall="6.5em">
        <p className="big">{!places.length ? "The ring is empty." : balanced ? `Balanced, with ${tubes(places.length)}.` : `It shakes, with ${tubes(places.length)}.`}</p>
        <p>
          {balanced || !places.length ? "" : `The sum of the arrows has the length ${Math.hypot(...sum).toFixed(2)}. `}
          {found[ring].length ? `So far you have balanced ${found[ring].join(", ")} of ${n}.` : `Nothing balanced yet with ${n} places.`}
        </p>
      </Said>
    </>
  );
}
