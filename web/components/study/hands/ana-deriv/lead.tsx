"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { AVERAGE, jumping, moments, speed, steps, way, type Way } from "./car";
import { REACH, lead, most, TS } from "./lead-of";
import "./deriv.css";

const [L, S, B] = [90, 205, 150];
const X = (t: number) => L + t * S;
const Y = (km: number) => B - km * 90;
const V = (kmh: number) => 510 - kmh * 0.48;
const clock = (t: number) => {
  const s = Math.round(t * 60);
  return `12:${String(Math.floor(s / 60)).padStart(2, "0")}:${String(s % 60).padStart(2, "0")}`;
};

/** The reader drives beside a steady car, and tries never to have the needle at 150. */
export default function Lead() {
  const [w, set] = useState<Way>([0, 2, 5.75, 7.75, 10]);
  const [kind, setKind] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const smooth = kind === 0;
  const hits = moments(w);
  const flat = jumping(w);
  const at = !smooth || hits === "always" ? [] : hits;
  const put = (i: number, km: number) => set(w.map((v, j) => (j === i ? clamp(AVERAGE * i + clamp(Math.round(km * 4) / 4, -REACH, REACH), w[i - 1], w[i + 1]) : v)));
  const curve = smooth ? TS.map((t) => `${X(t).toFixed(1)} ${Y(lead(w, t)).toFixed(1)}`) : w.map((_, i) => `${X(i)} ${Y(lead(w, i))}`);
  const needle = smooth ? `M${TS.map((t) => `${X(t).toFixed(1)} ${V(speed(w, t) * 60).toFixed(1)}`).join("L")}` : steps(w).map((v, i) => `M${X(i)} ${V(v * 60)}H${X(i + 1)}`).join("");
  const p = steps(w);
  const list = at.map(clock);
  return (
    <>
      <p>Help the driver. Pull the three points, and try never to have the needle at 150.</p>
      <Choose names={["the car has a speed at every moment", "the needle may jump"]} at={kind} on={setKind} label="The car" />
      <svg ref={svg} viewBox="0 0 960 520" className="art" role="group" aria-label="Above, the lead of the car over the steady one. Below, its needle.">
        <path className="goal" d={`M${L} ${B}H${X(4)}M${L} ${V(150)}H${X(4)}`} />
        <path className="axis" d={`M${L} ${V(0)}H${X(4)}`} />
        {at.map((t) => (
          <path key={t} className="guide" d={`M${X(t).toFixed(1)} ${Y(lead(w, t)).toFixed(1)}V${V(150)}`} />
        ))}
        <path className="hop hop-a" d={`M${curve.join("L")}`} />
        <path className="hop hop-a" d={needle} />
        {!smooth &&
          [1, 2, 3].map((i) =>
            p[i - 1] === p[i] ? null : (
              <g key={i}>
                <circle className="end-open" cx={X(i)} cy={V(p[i - 1] * 60)} r={5} />
                <circle className="end-open" cx={X(i)} cy={V(p[i] * 60)} r={5} />
              </g>
            ),
          )}
        {at.map((t) => (
          <circle key={t} className="found" cx={X(t).toFixed(1)} cy={V(150)} r={7} />
        ))}
        <text x={L - 18} y={Y(1) + 6} textAnchor="end">+1</text>
        <text x={L - 18} y={Y(0) + 6} textAnchor="end">0</text>
        <text x={L - 18} y={Y(-1) + 6} textAnchor="end">−1</text>
        <text x={L - 18} y={V(300) + 6} textAnchor="end">300</text>
        <text x={L - 18} y={V(150) + 6} textAnchor="end">150</text>
        <text x={L - 18} y={V(0) + 6} textAnchor="end">0</text>
        {[1, 2, 3].map((i) => (
          <Grip key={i} svg={svg} x={X(i)} y={Y(lead(w, i))} now={lead(w, i)} min={-REACH} max={REACH} says={`${dec(lead(w, i), 2)} kilometres ahead`} kind="b" label={`The lead after ${i} ${i === 1 ? "minute" : "minutes"}`} move={(_, y) => put(i, (B - y) / 90)} nudge={(d) => put(i, lead(w, i) + d / 4)} />
        ))}
      </svg>
      <p className="cap">Above, by how many kilometres your car is ahead of the steady one. Below, your needle, in kilometres an hour.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        {smooth ? (
          hits === "always" ? (
            <>
              <p className="big">The needle stands at 150 all the time.</p>
              <p>You drive beside the steady car. Pull a point.</p>
            </>
          ) : (
            <>
              <p className="big">
                {["", "Once", "Twice", "Three times", "Four times"][hits.length] ?? `${hits.length} times`} the needle shows 150: at about {list.length > 1 ? `${list.slice(0, -1).join(", ")} and ${list.at(-1)}` : list[0]}.
              </p>
              <p>{most(w)}</p>
            </>
          )
        ) : flat.length ? (
          <>
            <p className="big">{flat.length === 4 ? "The needle stands at 150 all the time." : `For ${flat.length === 1 ? "a whole minute" : "whole minutes"} the needle stands at 150.`}</p>
            <p>You can avoid it. In each minute your lead must grow or shrink.</p>
          </>
        ) : (
          <>
            <p className="big">You did it. The needle never shows 150.</p>
            <p>But where it jumps over 150, your lead has a corner, and the car has no speed at this moment.</p>
          </>
        )}
      </div>
    </>
  );
}
