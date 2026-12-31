"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { lateLoop, WIDTHS } from "./maps";
import "./mapping.css";

const [S, BASE, STEP, LEFT, SHOWN] = [150, 252, 98, 92, 6];
const Y = (t: number) => BASE - S * t;
const small = (v: number) => (v >= 0.001 ? dec(v, 4) : v.toExponential(1).replace("e-", " · 10⁻").replace(/⁻(\d+)$/, (_, d: string) => `⁻${[...d].map((c) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[+c]).join("")}`));

/** Along the string one unit is STEP, and upwards it is S. Beside the whole number at (x, y) the places and moments with a temperature above 1/2: |t − √2/n| < |u|(1 − 4|u|). */
const warm = (x: number, y: number) =>
  [-1, 1]
    .map((side) => {
      const edge = Array.from({ length: 21 }, (_, i) => (i / 20) * 0.25).map((u) => [x + side * STEP * u, S * u * (1 - 4 * u)]);
      return `M${edge.map(([a, b]) => `${a.toFixed(1)} ${(y - b).toFixed(1)}`).join("L")}L${edge.reverse().map(([a, b]) => `${a.toFixed(1)} ${(y + b).toFixed(1)}`).join("L")}Z`;
    })
    .join("");

/** The reader names a neighbourhood of the nail and the moment 0. The answer is a late loop where it is warm. */
export default function Nail() {
  const [span, setSpan] = useState(80);
  const [rule, setRule] = useState(0);
  const [c, setC] = useState(20);
  const [asked, setAsked] = useState(false);
  const svg = useRef<SVGSVGElement>(null);
  const r = span / 100;
  const width = (n: number) => WIDTHS[rule].at(c / 100, n);
  const a = lateLoop(r, width);
  const first = asked ? Math.max(1, a.n - 2) : 1;
  const change = (set: () => void) => {
    set();
    setAsked(false);
  };
  const move = (v: number) => change(() => setSpan(clamp(Math.round(v), 5, 150)));
  return (
    <>
      <p>
        Pull the span of time up or down, and choose how wide your open set is near each whole number n ≥ 1. Near 0 and the negative numbers it has the width <i>c</i>. In the rule <i>c</i> is <Scrub value={c} min={1} max={25} label="The number c in hundredths" on={(v) => change(() => setC(v))} /> hundredths.
      </p>
      <Choose names={WIDTHS.map((w) => w.name)} at={rule} on={(v) => change(() => setRule(v))} label="The width at the number n" />
      <svg ref={svg} viewBox="0 0 640 312" className="art maps" role="group" aria-label="Places near the whole numbers of the string, with moments upwards, and the neighbourhood that you name">
        <path className="frame" d={`M36 ${BASE}H628M36 ${BASE + 18}V12`} />
        <text x={18} y={BASE + 5}>0</text>
        <text x={18} y={Y(1) + 5}>1</text>
        <text x={18} y={20}>t</text>
        {Array.from({ length: SHOWN }, (_, i) => first + i).map((n, i) => {
          const [x, y] = [LEFT + STEP * i, Y(Math.SQRT2 / n)];
          const w = Math.max(1.5, STEP * width(n));
          return (
            <g key={n}>
              <rect className="wash" x={x - w} y={Y(r)} width={2 * w} height={S * r + Math.min(S * r, 18)} />
              <path className="thin" d={`M${x} ${BASE + 18}V12`} />
              <path className="wash wash--other deep" d={warm(x, y)} />
              <circle className="hole" cx={x} cy={y} r="4" />
              {asked && n === a.n && <circle className="pt pt--other" cx={x + STEP * a.u} cy={Y(a.t)} r="5" />}
              <text x={x} y={BASE + 42}>{n}</text>
            </g>
          );
        })}
        <Grip svg={svg} x={36} y={Y(r)} now={r} min={0.05} max={1.5} says={`up to ${dec(r)}`} kind="a" label="The end of the span of time" move={(_, y) => move(((BASE - y) / S) * 100)} nudge={(d) => move(span + d)} />
      </svg>
      <div className="choose">
        <button type="button" onClick={() => setAsked(true)}>
          Ask for an answer
        </button>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "10.6em" } as React.CSSProperties}>
        {asked ? (
          <>
            <p className="big">
              Near the number {a.n}, at the place {a.n} + <i>u</i> and at the moment {a.t.toFixed(a.digits)}, the temperature is about {dec(a.value)}. Here <i>u</i> is half of your width, about {small(a.u)}.
            </p>
            <p>
              The place lies within your width, which is about {small(width(a.n))}, and the moment is a fraction less than {dec(r)}. The missing moment is √2/{a.n}, about {(Math.SQRT2 / a.n).toFixed(a.digits + 2)}.
            </p>
          </>
        ) : (
          <p>
            Your neighbourhood is shaded, as far as it is seen here. It goes on at all whole numbers that are not drawn. Very narrow strips are drawn wider than they are, but the answer is calculated with your widths. In the coloured spots the temperature is greater than ½. Between them is a moment that is no fraction. The nail always has the temperature 0. Do you believe that it stays below ½ in your neighbourhood?
          </p>
        )}
      </div>
    </>
  );
}
