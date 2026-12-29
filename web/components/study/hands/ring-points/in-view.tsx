"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { and, minus, upTo } from "../ring-quotient/integers";
import { FIGURES } from "./points";
import "./points.css";

const GIVEN = [
  { x: 0, y: 0 },
  { x: 1, y: 1 },
  { x: 1, y: 0 },
  { x: 2, y: 1 },
];
const [U, X0, Y0] = [80, 280, 250];
const px = (x: number) => X0 + x * U;
const py = (y: number) => Y0 - y * U;
const DRAWN = [
  `M40 ${Y0}H520`,
  `M${px(1)} 10V390`,
  "M" + upTo(71).map((k) => k / 20 - 1.75).map((x) => `${px(x).toFixed(1)} ${py(x * x).toFixed(1)}`).join("L"),
  `M${px(Math.SQRT2)} ${Y0}A${Math.SQRT2 * U} ${Math.SQRT2 * U} 0 1 0 ${px(-Math.SQRT2)} ${Y0}A${Math.SQRT2 * U} ${Math.SQRT2 * U} 0 1 0 ${px(Math.SQRT2)} ${Y0}`,
];

/** A point of the plane that can be moved, and which of four curves are still seen near it. */
export default function InView() {
  const [{ x, y }, set] = useState(GIVEN[0]);
  const svg = useRef<SVGSVGElement>(null);
  const put = (a: number, b: number) => set({ x: clamp(Math.round(a), -2, 2), y: clamp(Math.round(b), -1, 2) });
  const seen = FIGURES.filter(({ f }) => f(x, y) === 0);
  const out = FIGURES.filter(({ f }) => f(x, y) !== 0);
  const name = `(${minus(x)}, ${minus(y)})`;
  return (
    <>
      <p>
        Each of the polynomials Y, X − 1, Y − X² and X² + Y² − 2 has a curve, and its multiples form a prime ideal. Let <i>P</i> be the ideal of the polynomials that are zero at the point. Pull the point. Or begin with
      </p>
      <Choose names={GIVEN.map((g) => `(${g.x}, ${g.y})`)} at={GIVEN.findIndex((g) => g.x === x && g.y === y)} on={(i) => set(GIVEN[i])} label="A point to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 560 400" className="art art--square near-plane" role="group" aria-label={`The point ${name}, two lines, a parabola and a circle`}>
          <defs>
            <clipPath id="near-plane-window">
              <rect x={30} y={6} width={500} height={388} />
            </clipPath>
            <clipPath id="near-plane-glass">
              <circle cx={px(x)} cy={py(y)} r={52} />
            </clipPath>
          </defs>
          <circle cx={px(x)} cy={py(y)} r={52} className="near-plane__glass" />
          <g clipPath="url(#near-plane-window)">
            {DRAWN.map((d, i) => (
              <path key={i} d={d} className="goal near-plane__out" />
            ))}
            <g clipPath="url(#near-plane-glass)">{DRAWN.map((d, i) => FIGURES[i].f(x, y) === 0 && <path key={i} d={d} className="goal near-plane__in" />)}</g>
          </g>
          <Grip svg={svg} x={px(x)} y={py(y)} now={x} min={-2} max={2} says={name} kind="a" label="The point" move={(a, b) => put((a - X0) / U, (Y0 - b) / U)} nudge={(d, up) => put(x + (up ? 0 : d), y + (up ? d : 0))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            Near {name} one sees {seen.length ? `${seen.length === 1 ? "one" : seen.length === 2 ? "two" : "three"} of the four curves.` : "none of the four curves."}
          </p>
          <p>
            {seen.length
              ? `${and(seen.map((s) => s.name))} ${seen.length > 1 ? "are" : "is"} zero at the point. So the prime ideal of its multiples lies in P${seen.length > 1 ? ", for each of them" : ""}.`
              : "Each of the four polynomials has a value other than 0 at the point."}
          </p>
          <p>
            {`${and(out.map((s) => s.name))} may ${out.length > 1 ? "each " : ""}stand in a denominator here, for ${out.length > 1 ? "they are" : "it is"} not zero at the point.`} The prime ideal {"{0}"}, whose figure is the whole plane, lies in every P, so it stays in view everywhere.
          </p>
        </div>
      </div>
    </>
  );
}
