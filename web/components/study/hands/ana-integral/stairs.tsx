"use client";

import { useRef, useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { Board, n1 } from "../ana-plane/parts";
import { num } from "../ana-plane/two";
import { areaOf, peakArea, peaks, power, sumOf } from "./areas";
import "./integral.css";

const UPTO = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 100, 1000, 10000, 100000, 1000000];
const [X, Y] = [(x: number) => n1(40 + x * 54), (y: number) => n1(270 - y * 230)];
const many = (n: number) => (n < 10000 ? String(n) : n === 1000000 ? "a million" : `${n / 1000} 000`);

/** The stairs 1 + 1/2ᵖ + … + 1/nᵖ over the curve 1/xᵖ, with the pieces between them pushed to the left. */
export default function Stairs() {
  const [{ p, i, peaky }, set] = useState({ p: 1, i: 5, peaky: false });
  const box = useRef<SVGSVGElement>(null);
  const n = UPTO[i];
  const f = peaky ? peaks : power(p);
  const [s, a] = peaky ? [n, peakArea(n)] : [sumOf(p, n), areaOf(p, n)];
  const seen = Math.min(n, 10);
  const steps = peaky ? 0.01 : 0.05;
  const curve = (from: number, to: number, shift = 0) => Array.from({ length: Math.round((to - from) / steps) + 1 }, (_, k) => `${X(from + k * steps - shift)} ${Y(f(from + k * steps))}`).join("L");
  return (
    <>
      <p>The boxes have the heights of the terms. Take the power that you want, and go on as far as you want.</p>
      <Choose names={["1/x with a power", "a narrow peak over each number"]} at={peaky ? 1 : 0} on={(k) => set((o) => ({ ...o, peaky: k === 1 }))} label="The function" />
      <Board w={640} h={300} box={box} label={`The first ${seen} boxes and the curve`}>
        {Array.from({ length: seen }, (_, k) => k + 1).map((k) => (
          <rect key={k} x={X(k)} y={Y(f(k))} width={54} height={n1(230 * f(k))} className="box-low" />
        ))}
        {!peaky &&
          Array.from({ length: seen === n ? n - 1 : seen }, (_, k) => k + 1).map((k) => <path key={k} className="box-more" d={`M${curve(k, k + 1, k)}V${Y(f(k))}H${X(0)}Z`} />)}
        <path className="pl-line pl-line--a" d={`M${curve(1, 11)}`} />
        <path className="pl-axes" d={`M20 ${Y(0)}H640`} />
        {[1, 5, 10].map((k) => (
          <text key={k} x={X(k)} y={290}>
            {k}
          </text>
        ))}
      </Board>
      <div className="duo__say" aria-live="polite" style={{ "--say": "11.5em" } as React.CSSProperties}>
        <p>
          {!peaky && (
            <>
              The power is <Scrub value={p} min={0.5} max={3} step={0.1} px={18} label="The power of x" show={(v) => num(v, 1)} on={(v) => set((o) => ({ ...o, p: Math.round(v * 10) / 10 }))} />.{" "}
            </>
          )}
          The last box is number <Scrub value={i} min={0} max={UPTO.length - 1} px={20} label="The number of the last box" show={(k) => many(UPTO[k])} on={(k) => set((o) => ({ ...o, i: k }))} />.
        </p>
        <p className="big">
          The boxes make {num(s, 3)}, and the area up to there is {num(a, 3)}.
        </p>
        <p>
          {peaky
            ? "The function goes up and down, so nothing can be pushed together. Every box adds 1, and all areas together stay below 1. The theorem says nothing here, and the two have nothing to do with each other."
            : `The boxes are ahead by ${dec(s - a, 3)}, always between 0 and 1. ${
                p <= 1
                  ? `The area up to n is ${p === 1 ? "ln n" : `(n to the power of ${num(1 - p, 1)}, minus 1)/${num(1 - p, 1)}`}. It passes every bound, ${p === 1 ? "though slowly, " : ""}and the boxes are ahead of it. So the sum has no value.`
                  : `The area never passes ${num(1 / (p - 1), 2)}, so the boxes never pass ${num(1 + 1 / (p - 1), 2)}. The sum has a value.${p < 1.3 ? " But it takes its time: go on and see." : ""}`
              }`}
        </p>
      </div>
    </>
  );
}
