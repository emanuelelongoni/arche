"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { GLUINGS, clash, fitted, height } from "./glue";
import "../top-limits/opens.css";
import "./built.css";

const FRACTION = ["0", "¼", "½", "¾", "1"];
const X = (t: number) => 40 + t * 320;
const UP = 46;
const Y = (v: number) => 230 - v * UP;
const RESULT = ["The glued space is a circle", "The glued space is an interval of half the length", "The glued space is an interval again"];

/** Where a point stands on the ground of the second picture, from above and from the side. */
function ground(t: number, how: number): [number, number] {
  if (how === 0) return [560 - 120 * Math.sin(2 * Math.PI * t), 240 + 34 * Math.cos(2 * Math.PI * t)];
  if (how === 1) return [470 + 180 * 2 * Math.min(t, 1 - t), 240];
  return [470 + 360 * (t < 0.25 ? t : t > 0.75 ? t - 0.5 : 0.25), 240];
}

/** The reader's own function on an interval whose points are glued. Is it a function on the glued space? */
export default function OwnFunction() {
  const svg = useRef<SVGSVGElement>(null);
  const [at, put] = useState([1, 3, 2, 1, 2]);
  const [how, glue] = useState(0);
  const bad = clash(at, how);
  const set = (i: number, v: number) => put(at.map((w, j) => (j === i ? clamp(Math.round(v * 2) / 2, 0, 4) : w)));
  const on = (t: number, v: number) => {
    const [x, y] = ground(t, how);
    return `${x.toFixed(1)} ${(y - 12 - v * UP).toFixed(1)}`;
  };
  const steps = Array.from({ length: 81 }, (_, i) => i / 80);
  const places = how === 0 ? steps.filter((_, i) => i % 5 === 0) : [0, 0.25, 0.5, 0.75, 1];
  // The heights that the function takes at the points that are glued to one another.
  const seam = how === 0 ? [at[0], at[4]] : how === 1 ? [] : [at[1], at[2], at[3]];
  const at0 = how === 0 ? 0 : 0.25;
  return (
    <>
      <p>A continuous function f on [0, 1]. Pull its points. Glued are</p>
      <Choose names={GLUINGS} at={how} on={glue} label="What is glued" />
      <svg ref={svg} viewBox="0 0 720 300" className="art art--square" role="group" aria-label="The function over the interval, and over the glued space">
        <path className="axis" d={`M${X(0)} 230H${X(1)}`} />
        <path className="graph" d={`M${at.map((v, i) => `${X(i / 4)} ${Y(v)}`).join("L")}`} />
        {at.map((v, i) => (
          <Grip key={i} svg={svg} x={X(i / 4)} y={Y(v)} now={v} min={0} max={4} kind={bad?.includes(i) ? "b" : "a"} label={`The value at ${FRACTION[i]}`} move={(_, py) => set(i, (230 - py) / UP)} nudge={(d) => set(i, v + d / 2)} />
        ))}
        {FRACTION.map((n, i) => (
          <text key={n} x={X(i / 4)} y={284}>
            {n}
          </text>
        ))}
        <path className="posts" d={places.map((t) => `M${ground(t, how).join(" ")}L${on(t, height(at, t))}`).join("")} />
        <path className="floor" d={`M${steps.map((t) => ground(t, how).join(" ")).join("L")}`} />
        <path className="graph" d={`M${steps.map((t) => on(t, height(at, t))).join("L")}`} />
        {seam.length > 0 && Math.max(...seam) > Math.min(...seam) && <path className="seam" d={`M${on(at0, Math.min(...seam))}L${on(at0, Math.max(...seam))}`} />}
        {seam.length > 0 && !bad && <circle className="seam--fits" cx={ground(at0, how)[0]} cy={ground(at0, how)[1] - 12 - seam[0] * UP} r={6} />}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{bad ? "This is no function on the glued space." : "This is a function on the glued space, and it is continuous there."}</p>
        <p>
          {bad
            ? `${FRACTION[bad[0]]} and ${FRACTION[bad[1]]} are one point now. But f has the value ${dec(at[bad[0]], 1)} at one and ${dec(at[bad[1]], 1)} at the other.`
            : "It takes the same value at glued points. Nothing else has to be checked, because f is continuous."}{" "}
          {RESULT[how]}
          {bad ? ", but over some of its points stands more than one value." : ", and over each of its points stands one value."}
        </p>
      </div>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" disabled={!bad} onClick={() => put(fitted(at, how))}>
          Make it fit
        </button>
      </p>
    </>
  );
}
