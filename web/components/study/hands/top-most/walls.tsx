"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import { Act, Said, graph, round } from "../ana-shared/plot";
import { climb, usual } from "./climbs";

const [C, ONE, FOOT, UP] = [480, 380, 300, 26];
const LEAST = 0.004;
const X = (x: number) => C + ONE * x;
const Y = (h: number) => FOOT - UP * h;
const show = (v: number) => (v < 0.0005 ? v.toFixed(5) : v < 10 ? v.toFixed(3) : v < 100 ? v.toFixed(1) : Math.round(v).toLocaleString("en-US"));

/** The line without 0 and the wall at the hole: two points, their old distance and their new one. */
export default function Walls() {
  const [p, setP] = useState([0.5, 0.25]);
  const svg = useRef<SVGSVGElement>(null);
  const put = (i: number, to: number) => {
    const x = Math.round(to * 1e4) / 1e4;
    const old = p[i];
    // The hole itself is no place. One can jump over it, but not stand on it.
    const free = Math.abs(x) < LEAST ? LEAST * (x === 0 ? Math.sign(old) : Math.sign(x)) : x;
    setP(p.map((v, j) => (j === i ? clamp(free, -1.2, 1.2) : v)));
  };
  const [x, y] = p;
  const [d, h] = [usual(x, y), climb(x, y)];
  const near = Math.max(Math.abs(x), Math.abs(y)) / 2 >= LEAST;
  const [hx, hy] = [1 / Math.abs(x), 1 / Math.abs(y)];
  return (
    <>
      <svg ref={svg} viewBox="0 0 960 340" className="art" role="group" aria-label="The line without 0, the wall at the hole, and two points">
        {[-1, 1].map((s) => (
          <path key={s} className="rl-thin" d={graph((v) => 1 / Math.abs(v), X, Y, s * 1.24, s * 0.08)} />
        ))}
        <path className="axis" d={`M${X(-1.24)} ${FOOT}H${X(1.24)}`} />
        <path className="rl-b" d={`M${round(X(Math.min(x, y)))} ${FOOT}H${round(X(Math.max(x, y)))}`} />
        {/* The way up is drawn at the higher point. */}
        <path className="rl-a" d={`M${round(X(hx > hy ? x : y))} ${round(Math.max(-20, Y(Math.min(hx, hy))))}V${round(Math.max(-20, Y(Math.max(hx, hy))))}`} />
        {p.map((v, i) => (
          <circle key={i} className="rl-dot" cx={round(X(v))} cy={round(Math.max(-40, Y(1 / Math.abs(v))))} r={7} />
        ))}
        <circle className="rl-open" cx={C} cy={FOOT} r={6} />
        <text x={C} y={FOOT + 32}>
          0
        </text>
        {p.map((v, i) => (
          <Grip key={i} svg={svg} x={X(v)} y={FOOT} now={v} min={-1.2} max={1.2} kind="b" label={i ? "The second point" : "The first point"} move={(px) => put(i, (px - C) / ONE)} nudge={(s) => put(i, v + s * Math.max(LEAST, Math.abs(v) / 20) * (Math.abs(v + s * LEAST) < LEAST ? 2 : 1))} />
        ))}
      </svg>
      <Said tall="8em">
        <p className="big">
          Along the line {show(d)}, up the wall {show(h)}. The new distance is {show(d + h)}.
        </p>
        <p>{h < 0.05 ? "Both points are at nearly the same height, so the wall adds almost nothing." : d < 0.1 + 1e-9 && h > 1 - 1e-9 ? "On the line they are neighbours, at most 0.1 apart. In the new distance they are more than 1 apart." : "Pull both points towards the hole."}</p>
        <p className="hands__acts">
          <Act on={() => setP([x / 2, y / 2])} off={!near || Math.min(Math.abs(x), Math.abs(y)) / 2 < LEAST}>
            Halve both numbers
          </Act>
          <Act on={() => setP([0.5, 0.25])}>Begin again</Act>
        </p>
      </Said>
      <p className="lab">Each time both numbers are halved, the way along the line is halved and the way up is doubled.</p>
    </>
  );
}
