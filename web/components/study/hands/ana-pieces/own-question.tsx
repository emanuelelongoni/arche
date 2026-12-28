"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { calculated, finger, LOADS, polygon, slopeDistance } from "./line";

const X = (x: number) => 20 + x * 520;
const FINE = Array.from({ length: 201 }, (_, i) => i / 200);
const [HIGH, LOW] = [175, 320];
/** A number with as many decimals as it needs to be seen. */
const show = (v: number) => (Math.abs(v) < 5e-7 ? "0" : dec(v, Math.abs(v) < 0.001 ? 6 : 4));

/** The reader's finger on a loaded string: the question for one height, its shape, and the product of the two errors. */
export default function OwnQuestion() {
  const [load, setLoad] = useState(0);
  const [m, setM] = useState(3);
  const [y, setY] = useState(0.5);
  const svg = useRef<SVGSVGElement>(null);
  const { f, u } = LOADS[load];
  const at = Array.from({ length: m + 1 }, (_, i) => i / m);
  const U = calculated(f, at);
  const z = finger(y);
  const W = at.map(z);
  const high = Math.max(...FINE.map((x) => Math.abs(u(x))));
  const deep = load === 3 ? 0.5 : 1;
  const base = load === 3 ? 105 : HIGH;
  const Y = (v: number) => Math.round((base - (v / high) * 150 * deep) * 10) / 10;
  const Z = (v: number) => Math.round((LOW - v * 400) * 10) / 10;
  const wrong = u(y) - polygon(at, U, y);
  const corner = at.some((c) => Math.abs(c - y) < 0.004);
  const one = slopeDistance(u, at, U);
  const two = corner ? 0 : slopeDistance(z, [...at, y].sort((a, b) => a - b), [...at, y].sort((a, b) => a - b).map((x) => polygon(at, W, x)), true);
  // A finger close to a corner is taken to be on it: a third cannot be written with two decimals.
  const put = (x: number) => {
    const near = at.find((c) => Math.abs(c - x) < 0.012);
    setY(near !== undefined && near > 0 && near < 1 ? near : Math.round(clamp(x, 0.02, 0.98) * 100) / 100);
  };
  return (
    <>
      <Choose names={LOADS.map((l) => l.name)} at={load} on={setLoad} label="The load" />
      <p>
        The string is calculated with <Scrub value={m} min={2} max={10} px={20} label="Number of pieces" on={(n) => setM(n)} /> equal pieces. Your finger asks for the height at one place.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 560 350" className="art" role="group" aria-label="Above the string and the polygon, below the shape of the question">
          <path className="axis" d={`M8 ${base}H552M8 ${LOW}H552`} />
          <path className="guide" d={`M${X(y).toFixed(1)} 12V${LOW}`} />
          <path className="goal" d={`M${FINE.map((x) => `${X(x).toFixed(1)} ${Y(u(x))}`).join("L")}`} />
          <path className="hop hop-b" d={`M${at.map((x, i) => `${X(x).toFixed(1)} ${Y(U[i])}`).join("L")}`} style={{ strokeWidth: 2.4 }} />
          {at.map((x, i) => (
            <circle key={i} cx={X(x).toFixed(1)} cy={Y(U[i])} r={4} style={{ fill: "var(--other)" }} />
          ))}
          <path className="goal" d={`M${X(0)} ${LOW}L${X(y).toFixed(1)} ${Z(z(y))}L${X(1)} ${LOW}`} />
          <path className="hop hop-b" d={`M${at.map((x, i) => `${X(x).toFixed(1)} ${Z(W[i])}`).join("L")}`} style={{ strokeWidth: 2.4 }} />
          <Grip svg={svg} x={Math.round(X(y) * 10) / 10} y={Z(z(y))} now={Math.round(y * 100) / 100} min={0} max={1} kind="a" label="Your finger" move={(px) => put((px - 20) / 520)} nudge={(d) => put(y + d * (at.some((c) => Math.abs(c - y) < 0.004) ? 0.02 : 0.01))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">{corner ? "The answer is exact." : <>The answer is wrong by {show(Math.abs(wrong))}.</>}</p>
          <p>{corner ? "The shape under your finger is a polygon with a corner where the calculation has one. It lies in the space, and the space does not see the error." : `The question cannot be asked in the space: its corner lies between two corners of the polygon.`}</p>
          <p>
            Measured by the slopes, the string is missed by {show(one)} and the question by {show(two)}. The product is {show(one * two)}, and the error of the answer is never greater.
          </p>
        </div>
      </div>
      <p className="lab">Above the string and what was calculated, below the shape of the question and its nearest polygon.</p>
    </>
  );
}
