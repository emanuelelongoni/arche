"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import { Act, Said, round } from "../ana-shared/plot";
import { correct, elbow, hand, off, type P } from "./joints";

const [CX, CY, ONE] = [235, 235, 108];
const X = (x: number) => CX + ONE * x;
const Y = (y: number) => CY - ONE * y;
const START: P = [0, Math.PI / 2];
const show = (v: number) => (v >= 0.0095 ? v.toFixed(3) : v < 1e-9 ? "less than 0.000000001" : v.toFixed(Math.min(9, 2 - Math.floor(Math.log10(v)))));

/** An arm with two joints that is to reach a target by corrections with one matrix. */
export default function Arm() {
  const [y, setY] = useState<P>([1.1, 1]);
  const [walk, setWalk] = useState<P[]>([START]);
  const [at, setAt] = useState<P>(START);
  const svg = useRef<SVGSVGElement>(null);
  const x = walk[walk.length - 1];
  const next = correct(x, at, y);
  const [e, h] = [elbow(x[0]), hand(x)];
  const error = off(x, y);
  const far = Math.hypot(...y) > 2;
  const n = walk.length - 1;
  const lost = Math.max(Math.abs(x[0]), Math.abs(x[1])) > 12;
  // The corrections go on from the present position, and a new target begins a new count.
  const put = (px: number, py: number) => {
    setY([clamp(Math.round(px * 100) / 100, -2.1, 2.1), clamp(Math.round(py * 100) / 100, -2.1, 2.1)]);
    setWalk([x]);
  };
  const again = () => {
    setY([1.1, 1]);
    setWalk([START]);
    setAt(START);
  };
  return (
    <>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 470 470" className="art art--square" role="group" aria-label="An arm with a shoulder, an elbow and a hand, and the target">
          <circle className="rl-field" cx={CX} cy={CY} r={2 * ONE} />
          <circle className="rl-thin" cx={CX} cy={CY} r={2 * ONE} />
          {walk.slice(-4, -1).map((w, i) => (
            <path key={i} className="rl-thin" d={`M${CX} ${CY}L${round(X(elbow(w[0])[0]))} ${round(Y(elbow(w[0])[1]))}L${round(X(hand(w)[0]))} ${round(Y(hand(w)[1]))}`} />
          ))}
          <path className="rl-a" d={`M${CX} ${CY}L${round(X(e[0]))} ${round(Y(e[1]))}L${round(X(h[0]))} ${round(Y(h[1]))}`} style={{ strokeWidth: 7, strokeLinecap: "round" }} />
          <circle className="rl-open" cx={CX} cy={CY} r={7} />
          <circle className="rl-open" cx={round(X(e[0]))} cy={round(Y(e[1]))} r={7} />
          <circle className="rl-dot" cx={round(X(h[0]))} cy={round(Y(h[1]))} r={8} />
          <Grip svg={svg} x={X(y[0])} y={Y(y[1])} now={y[0]} min={-2.1} max={2.1} says={`${y[0]} to the right and ${y[1]} up`} kind="b" label="The target" move={(px, py) => put((px - CX) / ONE, (CY - py) / ONE)} nudge={(d, up) => put(y[0] + (up ? 0 : d * 0.05), y[1] + (up ? d * 0.05 : 0))} />
        </svg>
        <Said tall="17em">
          <p className="big">{far ? "The target is farther away than the arm is long." : error < 5e-7 ? "The hand is there." : `The hand is off by ${show(error)}.`}</p>
          <p>
            {n === 0 ? "No correction yet for this target." : `${n} ${n === 1 ? "correction" : "corrections"}.`}{" "}
            {next === null
              ? "The arm was too straight, or folded, where the matrix was taken. It has no inverse that one could use."
              : lost && !far
                ? "The corrections do not come to rest. The matrix was taken too far from here."
                : far && n > 1
                  ? "No correction can help."
                  : !far && error >= 5e-7 && n > 7
                    ? "It takes long, or it does not come to rest. The matrix fits badly here."
                    : ""}
          </p>
          <p>Shoulder {((x[0] * 180) / Math.PI).toFixed(2)}°, elbow {((x[1] * 180) / Math.PI).toFixed(2)}°.</p>
          <p className="hands__acts">
            <Act on={() => next && setWalk([...walk, next])} off={next === null || lost || error < 1e-12}>
              Correct once
            </Act>
            <Act on={() => setAt(x)} off={at === x || lost}>
              Take the matrix here
            </Act>
            <Act on={again}>Begin again</Act>
          </p>
        </Said>
      </div>
      <p className="lab">Pull the target. The matrix is the one of the first position until you take a new one.</p>
    </>
  );
}
