"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { AVERAGE, jumping, moments, speed, steps, way, type Way } from "./car";
import "./deriv.css";

const [L, S, B] = [70, 210, 290];
const X = (t: number) => L + t * S;
const Y = (km: number) => B - km * 26;
const V = (kmh: number) => 500 - kmh * 0.27;
const clock = (t: number) => {
  const s = Math.round(t * 60);
  return `12:${String(Math.floor(s / 60)).padStart(2, "0")}:${String(s % 60).padStart(2, "0")}`;
};
const TS = Array.from({ length: 201 }, (_, i) => i / 50);

/** The reader drives from camera to camera in four minutes, and tries never to have the needle at 150. */
export default function Drive() {
  const [w, set] = useState<Way>([0, 1, 5, 7, 10]);
  const [kind, setKind] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const smooth = kind === 0;
  const hits = moments(w);
  const flat = jumping(w);
  const at = !smooth || hits === "always" ? [] : hits;
  const put = (i: number, km: number) => set(w.map((v, j) => (j === i ? clamp(Math.round(km * 2) / 2, w[i - 1], w[i + 1]) : v)));
  const p = steps(w);
  const curve = smooth ? TS.map((t) => `${X(t)} ${Y(way(w, t)).toFixed(1)}`) : w.map((km, i) => `${X(i)} ${Y(km)}`);
  const needle = smooth ? `M${TS.map((t) => `${X(t)} ${V(speed(w, t) * 60).toFixed(1)}`).join("L")}` : p.map((v, i) => `M${X(i)} ${V(v * 60)}H${X(i + 1)}`).join("");
  const list = at.map(clock);
  return (
    <>
      <p>You are the driver. Pull the three points: where is the car after one, two and three minutes? Try never to have the needle at 150.</p>
      <Choose names={["the car has a speed at every moment", "the needle may jump"]} at={kind} on={setKind} label="The car" />
      <svg ref={svg} viewBox="0 0 960 520" className="art" role="group" aria-label="Above the way of the car, below its needle">
        <path className="axis" d={`M${L} ${B}H${X(4)}M${L} ${V(0)}H${X(4)}`} />
        <path className="goal" d={`M${X(0)} ${Y(0)}L${X(4)} ${Y(10)}M${L} ${V(150)}H${X(4)}`} />
        {at.map((t) => (
          <path key={t} className="guide" d={`M${X(t)} ${Y(way(w, t))}V${V(150)}`} />
        ))}
        <path className="hop hop-a" d={`M${curve.join("L")}`} />
        <path className="hop hop-a" d={needle} />
        {at.map((t) => (
          <g key={t}>
            <path className="touch" d={`M${X(t) - 40} ${Y(way(w, t)) + (40 / S) * AVERAGE * 26}L${X(t) + 40} ${Y(way(w, t)) - (40 / S) * AVERAGE * 26}`} />
            <circle className="found" cx={X(t)} cy={V(150)} r={7} />
          </g>
        ))}
        <text x={L - 18} y={V(150) + 6} textAnchor="end">150</text>
        <text x={L - 18} y={V(0) + 6} textAnchor="end">0</text>
        <text x={L - 18} y={Y(10) + 6} textAnchor="end">10</text>
        <text x={L - 18} y={Y(0) + 6} textAnchor="end">0</text>
        {[1, 2, 3].map((i) => (
          <Grip key={i} svg={svg} x={X(i)} y={Y(w[i])} now={w[i]} min={w[i - 1]} max={w[i + 1]} says={`${w[i]} kilometres`} kind="b" label={`Where the car is after ${i} ${i === 1 ? "minute" : "minutes"}`} move={(_, y) => put(i, (B - y) / 26)} nudge={(d) => put(i, w[i] + d / 2)} />
        ))}
      </svg>
      <p className="cap">Above: the kilometres from the first camera. Below: the needle, in kilometres an hour.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        {smooth ? (
          hits === "always" ? (
            <>
              <p className="big">The needle stands at 150 all the time.</p>
              <p>You are the second car. Pull a point.</p>
            </>
          ) : (
            <>
              <p className="big">
                {["", "Once", "Twice", "Three times", "Four times"][hits.length] ?? `${hits.length} times`} the needle shows 150: at {list.length > 1 ? `${list.slice(0, -1).join(", ")} and ${list.at(-1)}` : list[0]}.
              </p>
              <p>At {hits.length === 1 ? "this moment" : "these moments"} your way is as steep as that of the second car, and your lead over it neither grows nor shrinks.</p>
            </>
          )
        ) : flat.length ? (
          <>
            <p className="big">{flat.length === 4 ? "The needle stands at 150 all the time." : `For ${flat.length === 1 ? "a whole minute" : "whole minutes"} the needle stands at 150.`}</p>
            <p>You can avoid it. In each minute the car must make more than 2.5 kilometres, or less.</p>
          </>
        ) : (
          <>
            <p className="big">You did it. The needle never shows 150.</p>
            <p>But where it jumps over 150 your way has a kink, and at this moment the car has no speed. The theorem says nothing about such a car.</p>
          </>
        )}
      </div>
    </>
  );
}
