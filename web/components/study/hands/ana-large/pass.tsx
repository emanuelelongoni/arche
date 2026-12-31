"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, graph } from "../ana-shared/plot";
import { dec } from "../numbers";
import { home, pass } from "./near";

const X = (t: number) => 230 + (210 * t) / Math.PI;

/** The same average, taken over circles of different size. */
export default function Pass() {
  const [at, setAt] = useState(8);
  const [n, setN] = useState(8);
  const r = 2 ** (at / 10);
  const top = pass(r, 0, n).size;
  const mean = home(n);
  const Y = (v: number) => 180 - (150 * v) / top;
  const nice = (v: number) => (v >= 100 ? Math.round(v).toLocaleString("en-US") : dec(v, v < 10 ? 3 : 1));
  return (
    <>
      <p>
        The radius of the circle is <Scrub value={at} min={-15} max={15} px={14} label="The radius, in tenths of a doubling" show={(v) => dec(2 ** (v / 10))} on={setAt} />, and there are <Scrub value={n} min={1} max={30} px={14} label="The number of steps" on={setN} /> steps. All values are divided by 3 to the power {n}.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 360" className="art art--square" role="img" aria-label={`The values on the circle. The largest is ${nice(top)}, the average ${dec(mean, 4)}.`}>
          <path className="axis" d="M20 180H440M230 20V340" />
          <path className="rl-dash" d={graph((t) => pass(r, t, n).size, X, Y, -Math.PI, Math.PI, 300)} />
          <path className="rl-dash" d={graph((t) => -pass(r, t, n).size, X, Y, -Math.PI, Math.PI, 300)} />
          <path className="rl-a" d={graph((t) => pass(r, t, n).real, X, Y, -Math.PI, Math.PI, 600)} />
          <path className="rl-b" d={`M20 ${Y(mean)}H440`} />
        </svg>
        <Said tall="14em">
          <p className="big">The average is {dec(mean, 4)}, and the largest value is {nice(top)}.</p>
          <p>The curve shows the real part once round the circle, with the positive real axis in the middle. The dashed curves are plus and minus the size. The straight line is the average.</p>
          <p>{at === 0 ? "On this circle the hill in the middle has the height 1. Outside the middle two thirds of the circle the size is at most 1 divided by 3 to the power n. For even n nothing is negative there, and for odd n nothing is positive." : "The average is the same on every circle. Look for the one where the largest value is smallest."}</p>
          <p>The picture is always drawn to the same height.</p>
        </Said>
      </div>
    </>
  );
}
