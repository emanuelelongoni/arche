"use client";

import { useRef, useState } from "react";
import { Grip, Scrub } from "../kit";
import { clamp } from "../numbers";
import { Said, round } from "../ana-shared/plot";
import { corners, digits, height } from "./mass";

const D = 5;
const ALL = 3 ** D;
const [X, Y] = [(x: number) => 20 + 430 * x, (y: number) => 450 - 430 * y];

/** The staircase that rises without a step. After n rounds most of it is level. */
export default function Stairs() {
  const [n, setN] = useState(1);
  const [k, setK] = useState(20);
  const svg = useRef<SVGSVGElement>(null);
  const three = digits(k, D);
  const { two, at } = height(three);
  const c = corners(n);
  const levels = c.flatMap(([x, y], i) => (i % 2 && i + 1 < c.length ? [[x, c[i + 1][0], y]] : []));
  const one = three.indexOf(1);
  const put = (v: number) => setK(clamp(Math.round(v), 0, ALL - 1));
  return (
    <>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 470 470" className="art art--square" role="group" aria-label={`The staircase after ${n} rounds`}>
          <path className="axis" d="M20 20V450H460" />
          <path className="rl-a" d={`M${c.map(([x, y]) => `${round(X(x))} ${round(Y(y))}`).join("L")}`} />
          <path className="rl-b" d={levels.map(([a, b]) => `M${round(X(a))} 456H${round(X(b))}`).join("")} />
          <path className="rl-thin" d={`M${round(X(k / ALL))} 450V${round(Y(at))}H20`} />
          <Grip svg={svg} x={X(k / ALL)} y={Y(at)} now={k} min={0} max={ALL - 1} says={`${k}/${ALL}, height ${at}`} kind="b" label="The place on the staircase" move={(px) => put(((px - 20) / 430) * ALL)} nudge={(d) => put(k + d)} />
        </svg>
        <Said tall="14em">
          <p>
            After <Scrub value={n} min={0} max={9} label="The number of rounds" on={setN} /> {n === 1 ? "round" : "rounds"} the level pieces have together the length {(1 - (2 / 3) ** n).toFixed(3)}.
          </p>
          <p>
            Your place is <b>0.{three.join("")}</b> in base three.
          </p>
          <p>{one < 0 ? "There is no 1 in it. Make each 2 a 1." : "Go up to the first 1, and make each 2 before it a 1."}</p>
          <p className="big">
            The height is 0.{two.join("")} in base two. This is {round(at * 10000) / 10000}.
          </p>
        </Said>
      </div>
      <p className="lab">Pull the point. It lies on the finished staircase. The orange line below shows where the ground is level already.</p>
    </>
  );
}
