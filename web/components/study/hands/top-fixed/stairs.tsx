"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { names, orbit } from "./near";

const KINDS: [string, (x: number) => number, (x: number) => number][] = [
  ["sin x", Math.sin, Math.asin],
  ["x/3", (x) => x / 3, (x) => 3 * x],
  ["x/(1 + x)", (x) => x / (1 + x), (x) => x / (1 - x)],
];
const X = (x: number) => 50 + 380 * x;
const Y = (y: number) => 410 - 380 * y;

/** The numbers of the orbit of 1, exactly where they are fractions. */
const PLACE: ((n: number) => string)[] = [
  (n) => (n === 0 ? "1" : `about ${orbit(Math.sin, 1, n)[n].toFixed(3)}`),
  (n) => (n === 0 ? "1" : `1/${3 ** n}`),
  (n) => (n === 0 ? "1" : `1/${n + 1}`),
];
const half = (n: number) => (n === 0 ? "1" : `1/${2 ** n}`);

/** The reader names the middle of the first stair, and two straight lines join it to the ends. All later stairs are forced by the first. */
export default function Stairs() {
  const [i, setI] = useState(0);
  const [v, setV] = useState(75);
  const [n, setN] = useState(1);
  const [, f, back] = KINDS[i];
  const h = names(f, back, v / 100);
  const a = orbit(f, 1, n);
  // Each stair is drawn through the images of the same points of the first one, so that no end and no middle is skipped.
  const first = Array.from({ length: 41 }, (_, k) => (k === 40 ? a[1] : 1 - ((1 - a[1]) * k) / 40));
  const line = Array.from({ length: n }, (_, j) => first.map((z) => `${round(X(orbit(f, z, j)[j]))} ${round(Y(h(z) * 2 ** -j))}`)).flat();
  const mid = orbit(f, (1 + f(1)) / 2, n - 1);
  return (
    <>
      <p>Translate into halving the step</p>
      <Choose names={KINDS.map(([k]) => k)} at={i} on={setI} label="The step" />
      <p>
        The middle of the first stair gets the name <Scrub value={v} min={52} max={98} px={6} label="The name of the middle of the first stair, in hundredths" show={(k) => dec(k / 100)} on={setV} />, and two straight lines join it to the two ends. Carry the names down over <Scrub value={n} min={1} max={12} px={16} label="The number of stairs" on={setN} /> {n === 1 ? "stair" : "stairs"}.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 440" className="art art--square" role="img" aria-label={`The dictionary over the first ${n} stairs`}>
          <path className="axis" d={`M${X(0)} ${Y(0)}H${X(1.03)}M${X(0)} ${Y(0)}V${Y(1.03)}`} />
          {a.slice(1).map((x, j) => (
            <rect key={j} className={j % 2 ? "rl-field" : "rl-wash"} x={round(X(x))} y={round(Y(2 ** -j))} width={round(X(a[j]) - X(x))} height={round(380 * 2 ** -(j + 1))} />
          ))}
          <path className="rl-a" d={"M" + line.join("L")} />
          {mid.map((x, j) => (
            <circle key={j} className={j ? "rl-dot" : "rl-dot--b"} cx={round(X(x))} cy={round(Y((v / 100) * 2 ** -j))} r={j ? 4 : 6} />
          ))}
          <text x={X(1)} y={Y(0) + 22} textAnchor="end">x</text>
          <text x={X(0) - 10} y={Y(1) + 6} textAnchor="end">h</text>
        </svg>
        <Said tall="13em">
          <p className="big">{n === 1 ? "Here you are free." : `Stair ${n} is forced by the first.`}</p>
          <p>
            Each stair goes from one point of the orbit of 1 to the next. The {n === 1 ? "first" : "last one drawn"} goes from {PLACE[i](n)} to {PLACE[i](n - 1)}, and its names go from {half(n)} to {half(n - 1)}.
          </p>
          <p>{n < 3 ? "Take more stairs. Then change the name of the middle, and watch the others." : i === 1 ? "The ends 3⁻ⁿ of the stairs fall faster than their names 2⁻ⁿ. What does this say about the slope at 0?" : "The stairs become narrow only slowly, but their names are halved each time. So the curve lies flat at 0."}</p>
        </Said>
      </div>
    </>
  );
}
