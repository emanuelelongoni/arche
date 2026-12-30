"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, graph, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { names, orbit } from "./near";

const KINDS: [string, (x: number) => number, (x: number) => number][] = [
  ["sin x", Math.sin, Math.asin],
  ["x/3", (x) => x / 3, (x) => 3 * x],
  ["x/(1 + x)", (x) => x / (1 + x), (x) => x / (1 - x)],
];
const X = (x: number) => 50 + 380 * x;
const Y = (y: number) => 410 - 380 * y;

/** The reader names the middle of the first stair. The rest of the dictionary is forced. */
export default function Stairs() {
  const [i, setI] = useState(0);
  const [v, setV] = useState(75);
  const [n, setN] = useState(1);
  const [, f, back] = KINDS[i];
  const h = names(f, back, v / 100);
  const a = orbit(f, 1, n);
  const mid = orbit(f, (1 + f(1)) / 2, n - 1);
  return (
    <>
      <p>Translate into halving the step</p>
      <Choose names={KINDS.map(([k]) => k)} at={i} on={setI} label="The step" />
      <p>
        The middle of the first stair gets the name <Scrub value={v} min={52} max={98} px={6} label="The name of the middle of the first stair, in hundredths" show={(k) => dec(k / 100)} on={setV} />. Carry the names down over <Scrub value={n} min={1} max={12} px={16} label="The number of stairs" on={setN} /> {n === 1 ? "stair" : "stairs"}.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 440" className="art art--square" role="img" aria-label={`The dictionary over the first ${n} stairs`}>
          <path className="axis" d={`M${X(0)} ${Y(0)}H${X(1.03)}M${X(0)} ${Y(0)}V${Y(1.03)}`} />
          {a.slice(1).map((x, j) => (
            <rect key={j} className={j % 2 ? "rl-field" : "rl-wash"} x={round(X(x))} y={round(Y(2 ** -j))} width={round(X(a[j]) - X(x))} height={round(380 * 2 ** -(j + 1))} />
          ))}
          <path className="rl-a" d={graph(h, X, Y, a[n], 1, 400)} />
          {mid.map((x, j) => (
            <circle key={j} className={j ? "rl-dot" : "rl-dot--b"} cx={round(X(x))} cy={round(Y(h(x)))} r={j ? 4 : 6} />
          ))}
          <text x={X(1)} y={Y(0) + 22} textAnchor="end">x</text>
          <text x={X(0) - 10} y={Y(1) + 6} textAnchor="end">h</text>
        </svg>
        <Said tall="13em">
          <p className="big">{n === 1 ? "Here you are free." : `Stair ${n} is forced by the first.`}</p>
          <p>
            Each stair goes from one point of the orbit of 1 to the next. The {n === 1 ? "first" : "last one drawn"} goes from {dec(a[n], 3)} to {dec(a[n - 1], 3)}, and its names go from {(2 ** -n).toPrecision(2).replace(/0+$/, "")} to {n === 1 ? "1" : (2 ** (1 - n)).toPrecision(2).replace(/0+$/, "")}.
          </p>
          <p>{n < 3 ? "Take more stairs. Then change the name of the middle, and watch the others." : i === 1 ? "With this step the curve reaches 0 soon. What slope would it have there?" : "The stairs become narrow only slowly, but their names are halved each time. So the curve lies flat at 0."}</p>
        </Said>
      </div>
    </>
  );
}
