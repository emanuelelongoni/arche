"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import { agree, at, onlyValue, sameGerm, type Broken } from "./germs";
import "../top-limits/opens.css";
import "./sheaves.css";

const F: Broken = [1, 1, 3, 2, 2, 3, 1, 1, 2];
const X = (t: number) => 24 + t * 74;
const Y = (v: number) => 212 - v * 48;
const FLOOR = 262;
const line = (f: Broken) => `M${f.map((v, i) => `${X(i)} ${Y(v)}`).join("L")}`;

/** The reader bends one function, and the page says at which places it has the same germ as another, and where only the same value. */
export default function OwnGerms() {
  const svg = useRef<SVGSVGElement>(null);
  const [g, bend] = useState<Broken>([3, 2, 3, 2, 2, 1, 2, 1, 3]);
  const [a, go] = useState(4);
  const [runs, points] = [agree(F, g), onlyValue(F, g)];
  const [value, germ] = [at(F, a) === at(g, a), sameGerm(F, g, a)];
  const to = (v: number) => go(clamp(Math.round(v * 2) / 2, 0.5, 7.5));
  const set = (i: number, v: number) => bend(g.map((w, j) => (j === i ? clamp(Math.round(v), 0, 4) : w)));
  return (
    <>
      <p>Two functions. Pull the points of one of them, and then the place a below.</p>
      <svg ref={svg} viewBox="0 0 640 310" className="art art--square" role="group" aria-label="Two functions, and the places where they have the same germ">
        <path className="strip__edge" d={`M${X(a)} 10V${FLOOR}`} />
        <path className="hand hand--2" d={line(F)} />
        <path className="hand hand--0" d={line(g)} />
        <path className="axis" d={`M${X(0)} ${FLOOR}H${X(8)}`} />
        {runs.map(([p, q]) => (
          <path key={p} className="agree" d={`M${X(p)} ${FLOOR}H${X(q)}`} />
        ))}
        {points.map((p) => (
          <circle key={p} className="only-value" cx={X(p)} cy={FLOOR} r={6} />
        ))}
        {g.map((v, i) => (
          <Grip key={i} svg={svg} x={X(i)} y={Y(v)} now={v} min={0} max={4} kind="a" label={`The point number ${i + 1}`} move={(_, y) => set(i, (212 - y) / 48)} nudge={(d) => set(i, v + d)} />
        ))}
        <Grip svg={svg} x={X(a)} y={290} now={a} min={0.5} max={7.5} kind="b" label="The place a" move={(x) => to((x - 24) / 74)} nudge={(d) => to(a + d / 2)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.5em" } as React.CSSProperties}>
        <p className="big">{germ ? "At a they have the same germ." : value ? "At a they have the same value, but not the same germ." : "At a they have different values, so also different germs."}</p>
        <p>
          {germ
            ? "They agree on an open interval around a. So at all places of this interval they have the same germ too."
            : value
              ? "On every open interval around a, however small, they differ somewhere."
              : "Two functions that are continuous and differ at a also differ near a."}
        </p>
        <p>
          {runs.length ? "The thick parts of the line, without their ends, are the places with the same germ." : "There is no place with the same germ."}
          {points.length > 0 && ` At the ${points.length === 1 ? "small circle" : "small circles"} only the value is the same.`}
        </p>
      </div>
    </>
  );
}
