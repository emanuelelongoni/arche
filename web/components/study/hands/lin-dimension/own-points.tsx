"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub, signed } from "../kit";
import { q } from "../lin-shared/exact";
import { Combination } from "../lin-shared/parts";
import { clamp } from "../numbers";
import { at, forced, nothing, through } from "./points";

const GIVEN = [
  { name: "3, 1, 4, 1, 5", v: [3, 1, 4, 1, 5] },
  { name: "on a line", v: [0, 1, 2, 3, 4] },
  { name: "four places", v: [3, 1, 4, 1] },
  { name: "six that fit", v: [2, 0, 0, 2, 6, 12] },
];
const SPARE = [3, 1, 4, 1, 5, 9];
const [LOW, HIGH] = [-6, 12];
const X = (x: number) => 40 + x * 80;
const Y = (y: number) => 290 - y * 21;
const POWERS = [undefined, <i key={1}>x</i>, <i key={2}>x²</i>, <i key={3}>x³</i>, <i key={4}>x⁴</i>];

/** Values of the reader's own at 0, 1, 2, …: how many polynomials of degree at most 4 have them? */
export default function OwnPoints() {
  const svg = useRef<SVGSVGElement>(null);
  const [v, set] = useState(GIVEN[0].v);
  const [more, add] = useState(0);
  const k = v.length;
  const c = through(v.slice(0, 5));
  const extra = k < 5 ? more : 0;
  const curve: string[] = [];
  for (let i = -8; i <= 108; i++) {
    const x = i / 20;
    curve.push(`${X(x).toFixed(1)} ${clamp(Y(at(c, x) + extra * nothing(k, x)), -300, 900).toFixed(1)}`);
  }
  const degree = c.reduce((d, [n], i) => (n ? i : d), -1);
  const fits = k < 6 || forced(v) === v[5];
  const put = (i: number, y: number) => {
    const to = clamp(Math.round(y), LOW, HIGH);
    if (to !== v[i]) set(v.map((o, j) => (j === i ? to : o)));
  };
  return (
    <>
      <p>
        Values at <Scrub value={k} min={1} max={6} px={26} label="How many places" on={(n) => set(SPARE.slice(0, n).map((o, i) => v[i] ?? o))} /> {k === 1 ? "place" : "places"}. Pull the points up and down. Or begin with
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.v.join() === v.join())} on={(i) => set(GIVEN[i].v)} label="Values to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 480 440" className="art art--square" role="group" aria-label={`The values ${v.map(signed).join(", ")}`}>
          <svg x={0} y={0} width={480} height={440} viewBox="0 0 480 440" overflow="hidden">
            <path d={`M0 ${Y(0)}H480M${X(0)} 0V440`} className="axis" />
            <path d={`M${curve.join("L")}`} className={`hop ${fits ? "hop-a" : "goal"}`} />
          </svg>
          {v.map((_, i) => (
            <text key={i} x={X(i) + (i ? 0 : 13)} y={Y(0) + 24}>
              {i}
            </text>
          ))}
          {v.map((y, i) => (
            <Grip key={i} svg={svg} x={X(i)} y={Y(y)} now={y} min={LOW} max={HIGH} kind={i === 5 && !fits ? "b" : "a"} label={`The value at ${i}`} move={(_, py) => put(i, (290 - py) / 21)} nudge={(d) => put(i, y + d)} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="lab">Polynomials of degree at most 4 with these values</p>
          <p className="big">{k === 5 ? "There is exactly one." : k < 5 ? "There are many." : fits ? "There is one, by luck." : "There is none."}</p>
          <p>
            {k < 5 ? "One is " : k === 5 ? "It is " : "Through the first five goes only "}
            <Combination of={c.map((n, j) => ({ c: n, v: POWERS[j] })).reverse()} />
            {k === 6 ? `, and at 5 it has the value ${signed(forced(v))}. ${fits ? "You asked for just this." : `You asked for ${signed(v[5])}.`}` : "."}
            {k === 5 && degree < 4 && (degree < 0 ? " It is the polynomial 0." : ` This time the degree is only ${degree}.`)}
          </p>
          {k < 5 ? (
            <p>
              Add <Scrub value={more} min={-3} max={3} step={0.5} px={22} label="How much is added" show={(n) => signed(n)} on={add} /> times <i>x</i>
              {k > 1 && (
                <>
                  (<i>x</i> − 1){k > 3 ? <>⋯(<i>x</i> − {k - 1})</> : k > 2 && <>(<i>x</i> − 2)</>}
                </>
              )}
              . {k === 1 ? "It is 0 at your place, and so its value there stays" : "This is 0 at all your places, and so the values stay"}. From dimension 5 to dimension {k} something must be lost.
            </p>
          ) : (
            <p>{k === 5 ? "Pull at one point. The whole curve changes, but there is always one, and never two." : "A space of dimension 5 cannot reach all lists of six values. But there are never two."}</p>
          )}
        </div>
      </div>
    </>
  );
}
