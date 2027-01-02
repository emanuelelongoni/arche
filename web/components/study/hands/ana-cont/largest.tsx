"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { best } from "./knots";
import "./cont.css";

const [L, S, B, H] = [40, 520, 330, 290];
const X = (x: number) => L + x * S;
const Y = (y: number) => B - y * H;

/** The reader's own function, from which an end or one value can be taken away. Does it have a largest value? */
export default function Largest() {
  const [k, setK] = useState([0.3, 0.55, 0.4, 0.6, 0.9]);
  const [left, setLeft] = useState(true);
  const [right, setRight] = useState(true);
  const [moved, setMoved] = useState(false);
  const svg = useRef<SVGSVGElement>(null);
  const { sup, at, runs } = best(k, left, right, moved);
  const lift = (i: number, v: number) => setK(k.map((o, j) => (j === i ? clamp(Math.round(v * 20) / 20, 0, 1) : o)));
  const ends = [
    { name: "The left end belongs to it", on: left, set: setLeft },
    { name: "The right end belongs to it", on: right, set: setRight },
    { name: "The value at ½ is moved to 0", on: moved, set: setMoved },
  ];
  /** A value that was 0 already is not moved. */
  const torn = moved && k[2] > 0;
  /** What is left of the five heights. */
  const told = k.map((v, i) => (i === 0 && !left) || (i === 4 && !right) ? "no value at this end" : dec(i === 2 && torn ? 0 : v, 2));
  const kept = left && right && !torn;
  const where = (x: number) => (x === 0 ? "the missing left end" : x === 1 ? "the missing right end" : "½, where the function is not continuous");
  return (
    <>
      <p>Pull the five points. Then take something away from the theorem.</p>
      <div className="choose" role="group" aria-label="The conditions">
        {ends.map((e) => (
          <button key={e.name} type="button" aria-pressed={e.on} onClick={() => e.set(!e.on)}>
            {e.name}
          </button>
        ))}
      </div>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 370" className="art art--square" role="group" aria-label={`The graph from 0 to 1 joins the original heights ${k.map((v) => dec(v, 2)).join(", ")} at 0, ¼, ½, ¾ and 1 by straight lines. What is taken away or moved is only the value at a single point. The values at the five points are now: ${told.join(", ")}`}>
          <path className="axis" d={`M${X(0)} ${B + 14}H${X(1)}`} />
          <path className="guide" d={`M${X(0)} ${Y(sup)}H${X(1)}`} />
          <path className="hop hop-a tale" d={`M${k.map((v, i) => `${X(i / 4)} ${Y(v)}`).join("L")}`} />
          {k.map((v, i) => (
            <Grip key={i} svg={svg} x={X(i / 4)} y={Y(v)} now={v} min={0} max={1} kind="a" label={`Original height ${i + 1}`} move={(_, py) => lift(i, (B - py) / H)} nudge={(d) => lift(i, v + d / 20)} />
          ))}
          {[!left && 0, !right && 4, torn && 2].map((i) => typeof i === "number" && <circle key={i} className="missing" cx={X(i / 4)} cy={Y(k[i])} r={9} />)}
          {moved && <circle className="dot-a" cx={X(1 / 2)} cy={Y(0)} r={torn ? Math.min(6, k[2] * H - 10.3) : 6} />}
          {at !== null && <circle className="crowned" cx={X(at)} cy={Y(sup)} r={16} />}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{at !== null ? `The largest value is ${dec(sup, 2)}, at ${dec(at, Number.isInteger(at * 4) ? 2 : 3)}.` : "There is no largest value."}</p>
          <p>
            {at === null
              ? `The least upper bound is ${dec(sup, 2)}. Points whose values come close to it run ${runs.length > 1 ? "to such places as " : "to "}${where(runs[0])}${runs.length > 1 ? ` and ${where(runs[1])}` : ""}.`
              : kept
                ? "However you pull the points, there will be one. This is the theorem."
                : "A condition is missing, and still there is a largest value. It is taken at a place that you have not touched. Can you make it disappear?"}
          </p>
        </div>
      </div>
    </>
  );
}
