"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { minus, poly } from "../ring-quotient/integers";
import { complexValue } from "./points";

const GIVEN = [
  [1, 1, 0, 1],
  [2, 0, 1],
  [5, -4, 1],
  [2, 1],
];
const [U, X0, Y0] = [68, 280, 200];
const px = (x: number) => X0 + x * U;
const py = (y: number) => Y0 - y * U;
const word = (x: number, y: number) => (y ? `${x ? `${minus(x)} ${y < 0 ? "−" : "+"} ` : y < 0 ? "−" : ""}${Math.abs(y) === 1 ? "" : Math.abs(y)}i` : minus(x));

/** A place z of the polynomials with real coefficients, its mirror image, and the two values of a polynomial. */
export default function TwoPlaces() {
  const [z, to] = useState({ x: 1, y: 1 });
  const [at, set] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const put = (x: number, y: number) => to({ x: clamp(Math.round(x), -3, 3), y: clamp(Math.round(y), -2, 2) });
  const [u, v] = complexValue(GIVEN[at], z.x, z.y);
  const zero = !u && !v;
  return (
    <>
      <p>Move the place, and read this polynomial there:</p>
      <Choose names={GIVEN.map((c) => poly(c))} at={at} on={set} label="Which polynomial" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 560 400" className="art art--square" role="group" aria-label={z.y ? `The places ${word(z.x, z.y)} and ${word(z.x, -z.y)}` : `The place ${word(z.x, 0)}`}>
          <path d={`M40 ${Y0}H520`} className="goal" />
          <path d={`M${X0} 24V376`} className="axis" />
          <text x={530} y={Y0 - 10} className="num--pale" style={{ textAnchor: "end" }}>
            real
          </text>
          {z.y !== 0 && <path d={`M${px(z.x)} ${py(z.y)}V${py(-z.y)}`} className="guide" />}
          {z.y !== 0 && <circle cx={px(z.x)} cy={py(-z.y)} r={9} className="dot-b" />}
          <Grip svg={svg} x={px(z.x)} y={py(z.y)} now={z.x} min={-3} max={3} says={word(z.x, z.y)} kind="a" label="The place" move={(x, y) => put((x - X0) / U, (Y0 - y) / U)} nudge={(d, up) => put(z.x + (up ? 0 : d), z.y + (up ? d : 0))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">
            At {word(z.x, z.y)} the value is {word(u, v)}.
          </p>
          {z.y ? (
            <p>
              At {word(z.x, -z.y)}, on the other side of the real line, it is {word(u, -v)}
              {v ? ", the conjugate" : ", the same, since it is real"}.
            </p>
          ) : (
            <p>This place lies on the real line. It is its own mirror image.</p>
          )}
          <p>
            {zero
              ? z.y
                ? "The polynomial is zero at both. So it lies in the ideal that belongs to the two."
                : "So the polynomial lies in the ideal of this place."
              : z.y
                ? "The polynomial is zero at neither. For every real polynomial it is both or neither, so the two places give one ideal."
                : "So the polynomial does not lie in the ideal of this place."}
          </p>
        </div>
      </div>
    </>
  );
}
