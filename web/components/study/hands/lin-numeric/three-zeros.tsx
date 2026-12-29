"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { atMost, poly } from "./calc";

const GIVEN = [
  { name: "Three different ones", at: [2, 5, 9] },
  { name: "Two crowds", at: [1.8, 2, 2.2, 7.8, 8, 8.2, 8.4] },
  { name: "One far away", at: [1, 1.2, 1.4, 1.6, 9.5] },
  { name: "Spread out", at: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] },
];
const [X0, U, Y0, V] = [40, 62, 170, 110];
const X = (t: number) => X0 + t * U;
const Y = (q: number) => Y0 - clamp(q, -4, 4) * V;

/** Eigenvalues on a line, and a polynomial with the value 1 at 0 whose three zeros the reader puts where they want. */
export default function ThreeZeros() {
  const [which, setWhich] = useState(1);
  const [zeros, setZeros] = useState([3, 5, 7]);
  const svg = useRef<SVGSVGElement>(null);
  const { at } = GIVEN[which];
  const values = at.map((t) => poly(zeros, t));
  const most = Math.max(...values.map(Math.abs));
  const worst = at[values.findIndex((v) => Math.abs(v) === most)];
  const put = (i: number, t: number) => setZeros(zeros.map((z, j) => (j === i ? clamp(Math.round(t * 20) / 20, 0.4, 10.6) : z)));
  return (
    <>
      <p>The marks on the line are the eigenvalues of a matrix. Pull the three zeros of Q, so that Q is small at every mark. What it does between them does not matter.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={which} on={setWhich} label="Eigenvalues" />
      <svg ref={svg} viewBox="0 0 720 340" className="art" role="group" aria-label="The graph of a polynomial with three zeros">
        <defs>
          <clipPath id="three-zeros-field">
            <rect x={0} y={0} width={720} height={340} />
          </clipPath>
        </defs>
        <path className="axis" d={`M${X(0)} ${Y0}H715`} />
        <path className="axis" d={`M${X(0)} 20V320`} />
        <path clipPath="url(#three-zeros-field)" className="goal" d={`M${Array.from({ length: 216 }, (_, i) => `${X(i / 20).toFixed(1)} ${Y(poly(zeros, i / 20)).toFixed(1)}`).join("L")}`} />
        <circle cx={X(0)} cy={Y(1)} r={5} style={{ fill: "var(--ink)" }} />
        <text x={X(0) - 18} y={Y(1) + 6}>
          1
        </text>
        {at.map((t, i) => (
          <g key={t} clipPath="url(#three-zeros-field)">
            <path className="gap" d={`M${X(t)} ${Y0}V${Y(values[i]).toFixed(1)}`} />
            <path className="goal" style={{ strokeWidth: 2.5 }} d={`M${X(t)} ${Y0 - 9}V${Y0 + 9}`} />
          </g>
        ))}
        {zeros.map((z, i) => (
          <Grip key={i} svg={svg} x={X(z)} y={Y0} now={z} min={0.4} max={10.6} kind="b" label={`Zero number ${i + 1}`} move={(x) => put(i, (x - X0) / U)} nudge={(d) => put(i, z + d / 20)} />
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em" } as React.CSSProperties}>
        <p className="big">
          {most < 1e-9 ? "Q is 0 at every eigenvalue. Three steps, and the method is there." : most >= 1 ? `At the mark ${dec(worst, 1)} your Q has the size ${dec(most, most < 1.05 ? 2 : 1)}. It promises nothing.` : `After three steps at most ${atMost(most * 100, 1)}% of the error is left.`}
        </p>
        <p>
          {most < 1e-9
            ? "The method finds such a polynomial by itself, and nobody has to tell it the eigenvalues."
            : most >= 1
              ? "Another polynomial may still promise much."
              : `The worst mark is ${dec(worst, 1)}. The error is measured in the length that belongs to A. The method takes the best Q, so it is at least as good as yours.`}
        </p>
      </div>
    </>
  );
}
