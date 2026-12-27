"use client";

import { useRef } from "react";
import { Choose, Grip, kept } from "../kit";
import { Say, and } from "../ring-shared/parts";
import { PLACES, angle, common, degrees, largest, sorted, wrap } from "./points";
import "./circle.css";

/** The four zeros of f and the four of g. */
const own = kept({ f: [0, 6, 12, 18], g: [0, 0, 6, 12] });
const GIVEN = [
  { name: "the opening", f: [0, 6, 12, 18], g: [0, 0, 6, 12] },
  { name: "one place in common", f: [6, 14, 18, 22], g: [2, 6, 10, 0] },
  { name: "two places in common", f: [0, 6, 12, 18], g: [3, 6, 12, 21] },
];
const [C, R] = [190, 100];
const at = (k: number, r: number) => [C + r * Math.cos(angle(k)), C - r * Math.sin(angle(k))].map((x) => Number(x.toFixed(2)));
const list = (l: number[]) => {
  const all = [...new Set(l)];
  return and(all.map((k) => `${degrees(k)}${l.filter((x) => x === k).length > 1 ? ["", "", " twice", " three times", " four times"][l.filter((x) => x === k).length] : ""}`));
};

/** Two functions given by their zeros on the circle. The zeros that they share decide whether there is a greatest common divisor. */
export default function OwnZeros() {
  const now = own.use();
  const { f, g } = now;
  const svg = useRef<SVGSVGElement>(null);
  const m = common(f, g);
  const best = largest(f, g);
  const places = new Set(m).size;
  const move = (key: "f" | "g", i: number, k: number) => own.set({ [key]: own.now()[key].map((x, j) => (j === i ? wrap(k) : x)) });
  const beads = (key: "f" | "g") =>
    now[key].map((k, i) => {
      const pile = now[key].slice(0, i).filter((x) => x === k).length;
      const [x, y] = at(k, key === "f" ? R + 22 + 20 * pile : R - 22 - 20 * pile);
      return <Grip key={`${key}${i}`} svg={svg} x={x} y={y} now={k * 15} min={0} max={360} says={degrees(k)} kind={key === "f" ? "a" : "b"} label={`Zero ${i + 1} of ${key}`} move={(px, py) => move(key, i, Math.round((Math.atan2(C - py, px - C) / (2 * Math.PI)) * PLACES))} nudge={(d) => move(key, i, k + d)} />;
    });
  return (
    <>
      <p>
        The four zeros of <i>f</i> are outside the circle, and those of <i>g</i> inside. Pull them round.
      </p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => x.f.join() === f.join() && x.g.join() === g.join())} on={(i) => own.set({ f: GIVEN[i].f, g: GIVEN[i].g })} label="Two functions to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 380 380" className="art art--square" style={{ maxWidth: 420, margin: "0 auto" }} role="group" aria-label={`f is 0 at ${list(sorted(f))}; g is 0 at ${list(sorted(g))}`}>
          <circle cx={C} cy={C} r={R} className="axis" />
          {[...new Set(m)].map((k) => (
            <path key={k} d={`M${at(k, R - 14).join(" ")}L${at(k, R + 14).join(" ")}`} className="chord-own" style={{ strokeDasharray: "none", strokeWidth: 5 }} />
          ))}
          <text x={C} y={C - 4} className="cap">
            {m.length}
          </text>
          <text x={C} y={C + 18} className="num--pale">
            common
          </text>
          {beads("f")}
          {beads("g")}
        </svg>
        <Say high="13em">
          <p className="big">{best.length > 1 ? "There is no greatest common divisor." : "There is a greatest common divisor."}</p>
          {m.length === 0 && <p>No zero is common. So only constants divide both, and 1 is a greatest common divisor.</p>}
          {m.length > 0 && <p>Common {m.length === 1 ? "is the zero" : "are the zeros"} {list(m)}.</p>}
          {m.length > 0 && m.length % 2 === 0 && <p>Their number is even. So one function has just these zeros, and every common divisor divides it.</p>}
          {m.length % 2 === 1 && places === 1 && (
            <p>
              Their number is odd, so one of them has to be left out. But they are all at one place, and it does not matter which. {best[0].length ? `What is left is ${list(best[0])}.` : "None is left, and 1 is a greatest common divisor."}
            </p>
          )}
          {best.length > 1 && (
            <>
              <p>Their number is odd, so one of them has to be left out, and it matters which. The largest that a common divisor can have are</p>
              <p>{best.map((b) => list(b)).join(", or ")}.</p>
              <p>None of these lists contains the others.</p>
            </>
          )}
        </Say>
      </div>
    </>
  );
}
