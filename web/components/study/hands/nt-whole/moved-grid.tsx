"use client";

import { useRef } from "react";
import { Choose, Grip, kept, signed } from "../kit";
import { clamp } from "../numbers";
import { One } from "../nt-division/parts";
import { moves } from "./field";
import { Axes, Dots, plus, root, to } from "./parts";
import "./whole.css";

const own = kept({ d: 3, a: 3, b: 1 });
const FIELDS = [2, 3, 10, -1];
const [U, W] = [24, 9];

/** The grid of all x + y√d, multiplied by a number a + b√d that the reader pulls: the image of the unit square, and which points are reached. */
export default function MovedGrid() {
  const { d, a, b } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const { N, reached, inverse } = moves(a, b, d);
  const put = (a: number, b: number) => own.set({ a: clamp(Math.round(a), -4, 4), b: clamp(Math.round(b), -3, 3) });
  const at = (x: number, y: number) => `${to(230 + x * U)} ${to(230 - y * U)}`;
  const r = root(d);
  const n = Math.abs(N);
  return (
    <>
      <p>
        The point ({"x, y"}) is the number <i>x</i> + <i>y</i>
        {r}. Pull the number by which everything is multiplied.
      </p>
      <Choose names={FIELDS.map((f) => root(f))} at={FIELDS.indexOf(d)} on={(i) => own.set({ d: FIELDS[i] })} label="The root in the field" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label={`The unit square multiplied by ${plus(a, b, r)}; the points that are reached are dark`}>
          <defs>
            <clipPath id="nt-moved">
              <rect x="4" y="4" width="452" height="452" />
            </clipPath>
          </defs>
          <Axes />
          <path className="nt-cell nt-cell--small" d={`M${at(0, 0)}L${at(1, 0)}L${at(1, 1)}L${at(0, 1)}Z`} />
          <path clipPath="url(#nt-moved)" className="nt-cell" d={`M${at(0, 0)}L${at(a, b)}L${at(a + d * b, a + b)}L${at(d * b, a)}Z`} />
          <Dots sx={U} w={W} h={W} on={reached} r={3.6} />
          <Grip svg={svg} x={230 + a * U} y={230 - b * U} now={a} min={-4} max={4} says={plus(a, b, r)} kind="a" label="The factor" move={(x, y) => put((x - 230) / U, (230 - y) / U)} nudge={(k, upright) => (upright ? put(a, b + k) : put(a + k, b))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            Times {plus(a, b, r)}: {N ? `area ${n}` : "all is 0"}.
          </p>
          {!N ? (
            <p>Everything falls into the one point 0. The determinant is 0, and there is no way back.</p>
          ) : (
            <>
              <p>
                The norm is {signed(N)}
                {N < 0 ? ". The minus sign says that the square was turned over" : ""}. {n === 1 ? "Every point is reached, also the number 1." : n <= 40 ? `One point in ${n} is reached.` : `Only one point in ${n} is reached.`}
              </p>
              <p>
                The inverse of {plus(a, b, r)} is {inverse!.m === 1 ? "" : "("}
                {plus(inverse!.a, inverse!.b, r)}
                {inverse!.m === 1 ? ", a number of the grid" : <One>) ⁄ {inverse!.m}</One>}.{" "}
                {n > 1 && (inverse!.m < n ? `The norm would do as a denominator, but ${inverse!.m} is enough. It is the first positive integer that is reached.` : `The first positive integer that is reached is ${n}.`)}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
