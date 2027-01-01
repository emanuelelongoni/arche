"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { Up } from "../grp-permutations/draw";
import { dec } from "../numbers";
import { lengths, mean } from "./roots";

const GIVEN = [
  { name: "all equal", n: 6, js: [1, 1, 1, 1] },
  { name: "one apart", n: 6, js: [1, 1, 1, 2] },
  { name: "in balance", n: 6, js: [0, 2, 4] },
  { name: "nearly on the circle", n: 12, js: [0, 0, 0, 0, 1] },
];
const R = 128;
const round = (x: number) => Math.round(x * 100) / 100;

/** The entries of a diagonal matrix as points of the circle. The reader pulls them, and sees what their average can be. */
export default function Average() {
  const [{ n, js }, set] = useState(GIVEN[1]);
  const svg = useRef<SVGSVGElement>(null);
  const at = (j: number, r = R) => [round(200 + r * Math.cos((2 * Math.PI * j) / n)), round(170 - r * Math.sin((2 * Math.PI * j) / n))];
  const put = (i: number, j: number) => set({ name: "", n, js: js.map((x, k) => (k === i ? ((j % n) + n) % n : x)) });
  const [x, y] = mean(n, js);
  const long = Math.hypot(x, y);
  const equal = js.every((j) => j === js[0]);
  const all = lengths(n, js);
  const product = all.reduce((a, b) => a * b, 1);
  const zero = long < 1e-9;
  return (
    <>
      <p>
        <Scrub value={js.length} min={1} max={6} px={26} label="How many roots" on={(d) => set({ name: "", n, js: Array.from({ length: d }, (_, i) => js[i] ?? js[js.length - 1]) })} /> {js.length === 1 ? "root" : "roots"} of unity, each a root of <i>z</i>
        <Up>{n}</Up> = 1, with the exponent <Scrub value={n} min={1} max={12} px={22} label="The exponent" on={(v) => set({ name: "", n: v, js: js.map((j) => j % v) })} />. Pull them round the circle.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.n === n && g.js.join() === js.join())} on={(i) => set(GIVEN[i])} label="Roots to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 400 340" className="art art--square" role="group" aria-label="The unit circle with the roots and their average">
          <circle cx={200} cy={170} r={R} className="axis" />
          {Array.from({ length: n }, (_, j) => (
            <path key={j} className="axis" d={`M${at(j, R - 5).join(" ")}L${at(j, R + 5).join(" ")}`} />
          ))}
          {js.map((j, i) => (
            <path key={i} className="guide" d={`M${at(j).join(" ")}L${round(200 + R * x)} ${round(170 - R * y)}`} />
          ))}
          <circle cx={200} cy={170} r={3} className="dot-a" />
          <circle cx={round(200 + R * x)} cy={round(170 - R * y)} r={9} className="found" />
          {js.map((j, i) => {
            const [gx, gy] = at(j, R + 20 * js.slice(0, i).filter((k) => k === j).length);
            return (
              <Grip
                key={i}
                svg={svg}
                x={gx}
                y={gy}
                now={j}
                says={`${j} of ${n} parts of a full turn`}
                kind="a"
                label={`Root ${i + 1}`}
                move={(a, b) => put(i, Math.round((Math.atan2(170 - b, a - 200) / (2 * Math.PI)) * n))}
                nudge={(d) => put(i, j + d)}
              />
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{equal ? "All equal: the average is on the circle." : zero ? "The average is 0." : `The average has the length ${dec(long, 3)}.`}</p>
          <p>
            {equal
              ? "Such an element acts as a scalar."
              : zero
                ? "This is an algebraic integer, but it says nothing about the element."
                : `It is inside the circle and not 0. So it is no algebraic integer. If the representation is irreducible, ${js.length} and the size of the class have a common divisor.`}
          </p>
          {!equal && !zero && (
            <p>
              Here is why. {all.length > 1 ? `Replace all roots by their powers, with each exponent prime to ${n}. The averages then have the lengths ${all.map((l) => dec(l, 2)).join(", ")}, and their product is ${product < 0.001 ? "less than 0.001" : dec(product, 3)}.` : `It is the rational number ${dec(x, 3)}, and not an integer.`} {all.length > 1 && "For an algebraic integer other than 0 it would be at least 1."}
            </p>
          )}
        </div>
      </div>
    </>
  );
}
