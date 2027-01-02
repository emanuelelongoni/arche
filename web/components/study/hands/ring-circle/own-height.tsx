"use client";

import { useRef } from "react";
import { Choose, Grip, kept, signed } from "../kit";
import { clamp } from "../numbers";
import { Say } from "../ring-shared/parts";
import { prime } from "./points";
import "./circle.css";

/** The height at which the sphere and the circle are cut, in quarters. */
const own = kept({ c: 1 });
const GIVEN = [
  { name: "at the top", c: 1 },
  { name: "lower down", c: 0.5 },
  { name: "above everything", c: 1.25 },
];
const [C, R] = [150, 88];
/** We look at the sphere a little from above: a circle in a horizontal plane becomes an ellipse with this ratio. */
const FLAT = 0.2;
const RISE = Math.sqrt(1 - FLAT * FLAT);

function Cut({ c, round }: { c: number; round: boolean }) {
  const svg = useRef<SVGSVGElement>(null);
  const up = round ? R * RISE : R;
  const y = C - c * up;
  const r = Math.sqrt(Math.max(0, 1 - c * c)) * R;
  const put = (v: number) => own.set({ c: clamp(Math.round(v * 4) / 4, -1.5, 1.5) });
  return (
    <svg ref={svg} viewBox="0 0 300 300" className="art art--square" role="group" aria-label={`${round ? "The sphere" : "The circle"}, cut at the height ${c}`}>
      {round && <path d={`M${C - R} ${C}a${R} ${R * FLAT} 0 0 0 ${2 * R} 0`} className="axis" />}
      {round && <path d={`M${C - R} ${C}a${R} ${R * FLAT} 0 0 1 ${2 * R} 0`} className="axis" strokeDasharray="3 5" />}
      <circle cx={C} cy={C} r={R} className="axis" />
      {round ? <path d={`M34 ${y + 20}L70 ${y - 20}H266L230 ${y + 20}Z`} className="chord-b" style={{ fill: "#f3cf9f", fillOpacity: 0.35 }} /> : <path d={`M34 ${y}H266`} className="chord-b" />}
      {round && r > 0 && <ellipse cx={C} cy={y} rx={r} ry={r * FLAT} className="chord-a" style={{ strokeWidth: 4 }} />}
      {!round && r > 0 && [-r, r].map((x) => <circle key={x} cx={C + x} cy={y} r={6} className="bar" />)}
      {Math.abs(c) === 1 && <circle cx={C} cy={y} r={6} className="bar" />}
      <Grip svg={svg} x={round ? 248 : 266} y={y} now={c} min={-1.5} max={1.5} says={`the height ${signed(c)}`} kind="b" label={round ? "Height of the plane" : "Height of the line"} move={(_, q) => put((C - q) / up)} nudge={(d) => put(c + d / 4)} />
      <text x={C} y={290} className="cap">
        {round ? "sphere" : "circle"}
      </text>
    </svg>
  );
}

/** The top is only one height. For each other one: does an integral domain remain, for real and for complex coefficients? */
export default function OwnHeight() {
  const { c } = own.use();
  const k = 1 - c * c;
  const [inside, edge] = [k > 0, k === 0];
  const word = (on: "sphere" | "circle", complex: boolean) => (prime(c, on, complex) ? <b>prime</b> : "not prime");
  const n = signed(c);
  return (
    <>
      <p>We have put the height equal to 1. Pull the plane, or the line, to another height.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.c === c)} on={(i) => own.set({ c: GIVEN[i].c })} label="A height to begin with" />
      <div className="duo duo--even">
        <Cut c={c} round />
        <Cut c={c} round={false} />
      </div>
      <table className="heights">
        <thead>
          <tr>
            <th scope="col">coefficients</th>
            <th scope="col">
              {n} − <i>z</i> on the sphere
            </th>
            <th scope="col">
              {n} − <i>y</i> on the circle
            </th>
          </tr>
        </thead>
        <tbody>
          {[false, true].map((complex) => (
            <tr key={String(complex)}>
              <th scope="row">{complex ? "complex" : "real"}</th>
              <td>{word("sphere", complex)}</td>
              <td>{word("circle", complex)}</td>
            </tr>
          ))}
        </tbody>
      </table>
      <Say high="8.5em">
        <p>
          On the sphere x² + y² = {signed(k)} remains.{" "}
          {edge
            ? "With real coefficients x² + y² cannot be split. With complex ones (x + iy)(x − iy) = 0, two lines."
            : `Here x² + y² ${inside ? "−" : "+"} ${Math.abs(k)} cannot be split, not even with complex coefficients. ${inside ? "The plane meets the sphere in a circle, in one piece." : "The plane does not meet the real sphere, and still an integral domain remains."}`}
        </p>
        <p>
          On the circle x² = {signed(k)} remains.{" "}
          {edge
            ? "So x · x = 0, and x is not 0."
            : inside
              ? "This number has two real square roots, so the product of two factors is 0. The line meets the circle in two points."
              : "This number has no real square root, so with real coefficients an integral domain remains. With complex ones it has two roots, and the product of two factors is 0."}
        </p>
      </Say>
    </>
  );
}
