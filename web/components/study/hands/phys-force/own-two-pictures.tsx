"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import "../ana-rates/rates.css";
import { between } from "./planes";

const GIVEN = [
  { name: "a short time", gap: 10 },
  { name: "a quarter of a turn", gap: 25 },
  { name: "half a turn", gap: 50 },
  { name: "nearly half", gap: 45 },
];
const [L, W, MID, U] = [40, 360, 170, 48];
/** The picture shows a turn and a half. */
const X = (t: number) => L + (t / 1.5) * W;
const Y = (x: number) => MID - x * U;
const FAN = [-2, -1, 0, 1, 2];
const quarter = (v: number) => clamp(Math.round(v * 4) / 4, -2, 2);

/** Two photographs of a body on a spring: which motions fit both. */
export default function OwnTwoPictures() {
  const [{ x1, x2, gap }, put] = useState({ x1: 1, x2: -1, gap: 25 });
  const set = (s: Partial<{ x1: number; x2: number; gap: number }>) => put((o) => ({ ...o, ...s }));
  const svg = useRef<SVGSVGElement>(null);
  const fit = between(x1, x2, gap / 100);
  const curve = (q: number) => {
    let d = "";
    let pen = false;
    for (let i = 0; i <= 300; i++) {
      const t = (i / 300) * 1.5;
      const x = x1 * Math.cos(2 * Math.PI * t) + q * Math.sin(2 * Math.PI * t);
      const ok = Math.abs(x) <= 3.3;
      if (ok) d += `${pen ? "L" : "M"}${X(t).toFixed(1)} ${Y(x).toFixed(1)}`;
      pen = ok;
    }
    return d;
  };
  const drawn = fit.kind === "one" ? [fit.q] : FAN;
  const halves = gap / 50;
  const must = halves % 2 ? -x1 : x1;
  /** So near to a multiple of half a turn that errors in the second picture grow. */
  const shaky = Math.abs(Math.sin((2 * Math.PI * gap) / 100)) < 0.35;
  const width = fit.kind === "one" ? Math.hypot(x1, fit.q) : 0;
  return (
    <>
      <p>
        A body on a spring without friction. Pull the two places to where the pictures show it. The second picture is taken <Scrub value={gap} min={5} max={150} step={5} px={10} label="The time between the pictures, in hundredths of a full turn" show={(v) => dec(v / 100)} on={(v) => set({ gap: v })} /> full turns after the first.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.gap === gap)} on={(i) => set({ gap: GIVEN[i].gap })} label="A time between the pictures" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 340" className="art art--square" role="group" aria-label={`Motions of a body on a spring that is at ${dec(x1)} at the beginning`}>
          <path className="axis" d={`M${L} ${MID}H${L + W + 14}`} />
          {[0.5, 1, 1.5].map((t) => (
            <g key={t}>
              <path className="axis" d={`M${X(t)} ${MID - 5}v10`} />
              <text x={X(t)} y={MID + 26}>
                {t === 0.5 ? "½" : t === 1 ? "1" : "1½"}
              </text>
            </g>
          ))}
          <path className="guide" d={`M${L} 14V326M${X(gap / 100).toFixed(1)} 14V326`} />
          {drawn.map((q) => (
            <path key={q} className={fit.kind === "none" ? "beside beside--broken" : fit.kind === "all" ? "beside" : "law"} d={curve(q)} />
          ))}
          <Grip svg={svg} x={L} y={Y(x1)} now={x1} min={-2} max={2} kind="a" label="The place in the first picture" move={(_, y) => set({ x1: quarter((MID - y) / U) })} nudge={(d) => set({ x1: quarter(x1 + d / 4) })} />
          <Grip svg={svg} x={Number(X(gap / 100).toFixed(1))} y={Y(x2)} now={x2} min={-2} max={2} kind="b" label="The place in the second picture" move={(_, y) => set({ x2: quarter((MID - y) / U) })} nudge={(d) => set({ x2: quarter(x2 + d / 4) })} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{fit.kind === "one" ? "Exactly one motion fits both pictures." : fit.kind === "all" ? "Infinitely many motions fit both pictures." : "No motion fits both pictures."}</p>
          <p>
            {fit.kind === "one"
              ? width < 1e-9
                ? "The body rests in the middle all the time."
                : `It swings as far as ${dec(width)} to each side.${shaky ? " So near to a multiple of half a turn, a small error in the second picture changes the swing about three times as much." : ""}`
              : `After ${gap === 50 ? "half a turn" : gap === 100 ? "one turn" : "one and a half turns"} every motion is ${halves % 2 ? "at the opposite place" : "back at its place"}, whatever its velocity was. So the second picture must show ${dec(must)}${fit.kind === "all" ? ", and it does. Five of the motions are drawn." : `, and not ${dec(x2)}.`}`}
          </p>
        </div>
      </div>
    </>
  );
}
