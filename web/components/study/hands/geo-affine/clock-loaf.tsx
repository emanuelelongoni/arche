"use client";

import { useRef, useState, type CSSProperties } from "react";
import { Grip, Scrub } from "../kit";
import { gcd } from "../numbers";
import { sums } from "./shares";
import "./loaf.css";

const [X, Y, R] = [230, 220, 160];
const list = (v: number[]) => (v.length === 1 ? `${v[0]}` : `${v.slice(0, -1).join(", ")} or ${v[v.length - 1]}`);

/** N people share 1 on a clock with M hours, and all get the same share. */
export default function ClockLoaf() {
  const [{ N, M, s }, set] = useState({ N: 5, M: 12, s: 3 });
  const svg = useRef<SVGSVGElement>(null);
  const at = (h: number, r = R) => {
    const a = (h / M) * 2 * Math.PI;
    return [X + r * Math.sin(a), Y - r * Math.cos(a)].map((v) => Math.round(v * 10) / 10);
  };
  const put = (v: number) => set({ N, M, s: ((v % M) + M) % M });
  const [end, g] = [(N * s) % M, gcd(N, M)];
  const [gx, gy] = at(s);
  const people = N === 1 ? "One person gets" : `${N} people get`;
  return (
    <div className="duo">
      <svg ref={svg} viewBox="0 0 460 440" className="art art--square clockface" role="group" aria-label={`A clock with ${M} hours. ${N} steps of ${s} lead from 0 to ${end}`}>
        {Array.from({ length: M }, (_, h) => (
          <g key={h}>
            <circle cx={at(h)[0]} cy={at(h)[1]} r={5} />
            <text x={at(h, R + 32)[0]} y={at(h, R + 32)[1] + 6}>
              {h}
            </text>
          </g>
        ))}
        <circle cx={at(1)[0]} cy={at(1)[1]} r={17} style={{ fill: "none" }} className="goal" />
        {s > 0 && <path className="hop hop-b" d={`M${Array.from({ length: N + 1 }, (_, k) => at((k * s) % M).join(" ")).join("L")}`} />}
        <circle cx={at(end)[0]} cy={at(end)[1]} r={11} className="dot-b" style={{ fill: "var(--field)" }} />
        <Grip svg={svg} x={gx} y={gy} now={s} min={0} max={M - 1} kind="a" label="The share of each person" move={(px, py) => put(Math.round((Math.atan2(px - X, Y - py) / (2 * Math.PI)) * M))} nudge={(d) => put(s + d)} />
      </svg>
      <div>
        <p>
          <Scrub value={N} min={1} max={12} label="Number of people" on={(v) => set({ N: v, M, s })} /> {N === 1 ? "person shares" : "people share"} 1 on a clock with <Scrub value={M} min={2} max={12} label="Hours of the clock" on={(v) => set({ N, M: v, s: s % v })} /> hours. The green point is the share of each.
        </p>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as CSSProperties}>
          <p className="big">
            {people} {s}{N > 1 && " each"}. {N > 1 && N * s >= M ? `This makes ${N * s}, and on this clock ${end}.` : `This makes ${end}.`}
          </p>
          <p>
            {g > 1
              ? `Both ${N} and ${M} are divisible by ${g}. So equal shares always add up to ${list(sums(N, M))}. No share will do, and there is no symmetric answer.`
              : end === 1
                ? `No other share does it. The numbers ${N} and ${M} have no common divisor except 1, so one can divide by ${N} on this clock, in exactly one way.`
                : `The numbers ${N} and ${M} have no common divisor except 1. So exactly one share leads to 1. Look for it.`}
          </p>
        </div>
      </div>
    </div>
  );
}
