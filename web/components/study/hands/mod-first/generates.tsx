"use client";

import { useRef, useState } from "react";
import { Choose, Grip, signed } from "../kit";
import { clamp } from "../numbers";
import { gcd, upTo } from "../ring-quotient/integers";
import { REACH, type Pair } from "./acts";

const RINGS = ["the integers", "the Gaussian integers", "pairs", "matrices"];
const [U, X0, Y0] = [36, 280, 200];
const px = (x: number) => X0 + x * U;
const py = (y: number) => Y0 - y * U;
const ALL: Pair[] = upTo(13).flatMap((i) => upTo(11).map((j): Pair => [i - 6, j - 5]));

/** One point of the plane with whole coordinates, and everything to which one of four rings can bring it. */
export default function Generates() {
  const [v, to] = useState<Pair>([2, 1]);
  const [at, set] = useState(1);
  const svg = useRef<SVGSVGElement>(null);
  const put = (x: number, y: number) => to([clamp(Math.round(x), -4, 4), clamp(Math.round(y), -4, 4)]);
  const [x, y] = v;
  const g = gcd(x, y);
  const norm = x * x + y * y;
  const both = x !== 0 && y !== 0;
  return (
    <>
      <p>Pull the point. Which other points does a ring reach from it? The ring that acts:</p>
      <Choose names={RINGS} at={at} on={set} label="Which ring acts" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 560 400" className="art art--square" role="group" aria-label={`The points that ${RINGS[at]} reach from (${x}, ${y})`}>
          <path d={`M50 ${Y0}H510M${X0} 10V390`} className="axis" />
          {ALL.map((w) => {
            const on = REACH[at](v, w);
            return <circle key={w.join()} cx={px(w[0])} cy={py(w[1])} r={on ? 6.5 : 2} className={on ? "found" : "bar"} opacity={on ? 1 : 0.35} />;
          })}
          <Grip svg={svg} x={px(x)} y={py(y)} now={x} min={-4} max={4} says={`(${signed(x)}, ${signed(y)})`} kind="a" label="The point" move={(a, b) => put((a - X0) / U, (Y0 - b) / U)} nudge={(d, up) => put(x + (up ? 0 : d), y + (up ? d : 0))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          {!norm ? (
            <>
              <p className="big">From (0, 0) no ring gets away.</p>
              <p>Every r sends 0 to 0.</p>
            </>
          ) : at === 0 ? (
            <>
              <p className="big">The points lie on one line.</p>
              <p>
                The integers reach the multiples of ({signed(x)}, {signed(y)}) and nothing else.
              </p>
            </>
          ) : at === 1 ? (
            <>
              <p className="big">{norm === 1 ? "Every point is reached." : `In large squares about one point in ${norm} is reached.`}</p>
              <p>
                The points form a mesh of squares. Two sides of one of them go from (0, 0) to ({signed(x)}, {signed(y)}) and to its quarter turn ({signed(-y || 0)}, {signed(x)}). Each square has the area {x < 0 ? `(${signed(x)})` : x}² + {y < 0 ? `(${signed(y)})` : y}² = {norm}.
              </p>
            </>
          ) : at === 2 ? (
            <>
              <p className="big">{both ? (Math.abs(x * y) === 1 ? "Every point is reached." : `In large squares about one point in ${Math.abs(x * y)} is reached.`) : "The points lie on an axis."}</p>
              <p>
                {both
                  ? `The two coordinates are multiplied separately. The first can be any multiple of ${Math.abs(x)}, the second any multiple of ${Math.abs(y)}.`
                  : `One coordinate is 0, and it stays 0. The other can be any multiple of ${g}.`}
              </p>
            </>
          ) : (
            <>
              <p className="big">{g === 1 ? "Every point is reached." : `Exactly the ${g}-fold points are reached.`}</p>
              <p>
                {g === 1
                  ? "The two coordinates have no common divisor greater than 1. So some combination of them is 1, and with it a matrix gets everywhere."
                  : `Both coordinates are divisible by ${g}, and no matrix can change this. Everything with this property is reached.`}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
