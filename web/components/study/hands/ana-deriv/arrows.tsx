"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { atMost } from "../at-most";
import { clamp, dec } from "../numbers";
import { average, fastest, inLine, long, position, when, type Arrow } from "./velocities";
import "./deriv.css";

const [C, U] = [230, 62]; // three units to each side
const TS = Array.from({ length: 121 }, (_, i) => (i / 120) * 3);
const at = ([x, y]: Arrow) => `(${dec(x, 2)}, ${dec(y, 2)})`;

/** The reader gives a walker four velocities, and looks for the average one among them. */
export default function Arrows() {
  const [vs, set] = useState<Arrow[]>([[2, 0], [0, 2], [-1, 1], [0, -1]]);
  const svg = useRef<SVGSVGElement>(null);
  const put = (i: number, x: number, y: number) => set(vs.map((v, j) => (j === i ? ([x, y].map((c) => clamp(Math.round(c * 2) / 2, -3, 3) || 0) as Arrow) : v)));
  const a = average(vs);
  const [M, way, hit] = [fastest(vs), long(position(vs, 3)), when(vs)];
  const path = TS.map((t) => position(vs, t));
  // The walk is drawn as large as fits, its start in the middle if it goes round.
  const [xs, ys] = [0, 1].map((c) => path.map((p) => p[c]));
  const span = Math.max(Math.max(...xs) - Math.min(...xs), Math.max(...ys) - Math.min(...ys), 2);
  const mid = [xs, ys].map((c) => (Math.max(...c) + Math.min(...c)) / 2);
  const P = ([x, y]: Arrow) => `${(C + ((x - mid[0]) / span) * 380).toFixed(1)} ${(C - ((y - mid[1]) / span) * 380).toFixed(1)}`;
  const Dot = ({ p, name }: { p: Arrow; name: string }) => {
    const [x, y] = P(p).split(" ").map(Number);
    return (
      <>
        <circle className="dot-a" cx={x} cy={y} r={6} />
        <text x={x} y={y + (y > 400 ? -14 : 28)} textAnchor="middle">{name}</text>
      </>
    );
  };
  return (
    <>
      <p>Pull the four arrows. They are the velocities after 0, 1, 2 and 3 seconds, and between them the velocity goes over evenly.</p>
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label="The velocities, and their average">
          <path className="axis" d="M30 230H430M230 30V430" />
          <circle className="guide" cx={C} cy={C} r={M * U} />
          {vs.map((v, i) => (
            <path key={i} className="arrow-shaft" d={`M${C} ${C}L${C + v[0] * U} ${C - v[1] * U}`} />
          ))}
          <path className="hop hop-a" d={`M${vs.map((v) => `${C + v[0] * U} ${C - v[1] * U}`).join("L")}`} />
          <circle className={hit === null ? "hole" : "found"} cx={C + a[0] * U} cy={C - a[1] * U} r={9} />
          {vs.map((v, i) => (
            <g key={i}>
              <Grip svg={svg} x={C + v[0] * U} y={C - v[1] * U} now={v[0]} min={-3} max={3} says={at(v)} kind="b" label={`The velocity after ${i} ${i === 1 ? "second" : "seconds"}`} move={(x, y) => put(i, (x - C) / U, (C - y) / U)} nudge={(d, up) => (up ? put(i, v[0], v[1] + d / 2) : put(i, v[0] + d / 2, v[1]))} />
              <text x={C + v[0] * U + 14} y={C - v[1] * U - 12}>{i}</text>
            </g>
          ))}
        </svg>
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label="The walk that belongs to them">
          <path className="hop hop-b" d={`M${P(path[0])}L${P(path[120])}`} />
          <path className="hop hop-a" d={`M${path.map(P).join("L")}`} />
          {way < 1e-9 ? (
            <Dot p={path[0]} name="start and end" />
          ) : (
            <>
              <Dot p={path[0]} name="start" />
              <Dot p={path[120]} name="end" />
            </>
          )}
        </svg>
      </div>
      <p className="cap">Left the velocities. The ring is their average, and the dotted circle has the radius of the largest speed. Right the walk.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
        <p>The average velocity is {at(a)}.</p>
        <p className="big">{hit === null ? "At no moment does the walker have it." : `After ${dec(hit, 2)} seconds the walker has it.`}</p>
        <p>
          {inLine(vs)
            ? "Your arrows all end on one straight line, and there one cannot go round the average. The next arrow may leave the line."
            : hit === null
              ? "The velocities make a path in the plane, and this path goes round the average. On a line it would have to go through it."
              : "The path of the velocities happens to go through the average. Move one arrow a little."}
        </p>
        <p>But the bound holds: the walker is never faster than {atMost(M, 2)}, and gets {dec(way, 2)} far in 3 seconds, not more than {atMost(3 * M, 2)}.</p>
      </div>
    </>
  );
}
