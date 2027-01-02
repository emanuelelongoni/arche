"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { round, Said } from "../ana-shared/plot";
import { Arrow } from "../set-complex/arrow";
import { exp, places, type Point } from "./growing";
import "../set-complex/complex.css";
import "./growing.css";

const [W, H, TX, CX, CY, TOP] = [560, 430, 92, 362, 215, 10];
const [SX, SY, R] = [52, 20, 70]; // the tower is drawn wider than it is, so that the hand can tell its places apart
const GOALS = [
  { name: "−1", length: 1, angle: Math.PI },
  { name: "1", length: 1, angle: 0 },
  { name: "i", length: 1, angle: Math.PI / 2 },
  { name: "−2", length: 2, angle: Math.PI },
];
const T = ([x, y]: Point): [number, number] => [round(TX + x * SX), round(CY - y * SY)];
const P = ([x, y]: Point): [number, number] => [round(CX + x * R), round(CY - y * R)];

/** On the left the exponent z, on the right the value of its power of e. The reader looks for all exponents with one value. */
export default function Storeys() {
  const [goal, aim] = useState(0);
  const [z, go] = useState<Point>([0.5, 1.5]);
  const [found, keep] = useState<number[]>([]);
  const svg = useRef<SVGSVGElement>(null);
  const all = places(GOALS[goal].length, GOALS[goal].angle, TOP);
  const hit = all.findIndex((s) => s[0] === z[0] && s[1] === z[1]);
  const put = (x: number, y: number, near = true) => {
    const p: Point = [clamp(Math.round(x * 10) / 10, -1, 1), clamp(Math.round(y * 10) / 10, -TOP, TOP)];
    const i = near ? all.findIndex((s) => Math.abs(s[0] - x) < 0.14 && Math.abs(s[1] - y) < 0.3) : all.findIndex((s) => Math.abs(s[0] - p[0]) < 0.051 && Math.abs(s[1] - p[1]) < 0.051);
    go(i < 0 ? p : all[i]);
    if (i >= 0 && !found.includes(i)) keep([...found, i]);
  };
  const way = Array.from({ length: 161 }, (_, i) => P(exp([(z[0] * i) / 160, (z[1] * i) / 160])).join(" ")).join("L");
  const value = exp(z);
  const rounds = Math.abs(z[1]) / (2 * Math.PI); // less than two, as far as the tower goes
  return (
    <>
      <p>
        On the left stands the exponent <i>z</i>, on the right <i>e</i>
        <sup>
          <i>z</i>
        </sup>. Pull <i>z</i> until the arrow ends in the ring. Then look for another place that does the same.
      </p>
      <Choose
        names={GOALS.map((g) => g.name)}
        at={goal}
        on={(i) => {
          aim(i);
          keep([]);
          go([0.5, 1.5]);
        }}
        label="Where the arrow shall end"
      />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label="The exponent z in a tall piece of the plane, and beside it its power of e">
          <rect className="gr-strip" x={TX - SX - 8} y={CY - TOP * SY - 8} width={2 * SX + 16} height={2 * TOP * SY + 16} rx={8} />
          <path className="rl-thin" d={`M${TX - SX} ${CY}H${TX + SX}M${TX} ${CY - TOP * SY}V${CY + TOP * SY}`} />
          <path className="rl-thin" d={`M${CX - 192} ${CY}H${CX + 192}M${CX} ${CY - 205}V${CY + 205}`} />
          <circle className="rl-dash" cx={CX} cy={CY} r={R} />
          <path className="rl-a" d={`M${way}`} />
          <Arrow from={P([0, 0])} to={P(value)} kind="b" />
          <circle className="rl-open" cx={P(exp(all[0]))[0]} cy={P(exp(all[0]))[1]} r={11} fillOpacity={0} />
          {found.map((i) => (
            <circle key={i} className="rl-dot" cx={T(all[i])[0]} cy={T(all[i])[1]} r={7} />
          ))}
          {[-10, -5, 0, 5, 10].map((y) => (
            <text key={y} className="rl-right" x={TX - SX - 16} y={CY - y * SY + (y === 10 ? 14 : y === -10 ? -4 : 5)}>
              {String(y).replace("-", "−")}
            </text>
          ))}
          <text x={CX + R + 15} y={CY + 24}>
            1
          </text>
          <Grip svg={svg} x={T(z)[0]} y={T(z)[1]} now={Number(z[1].toFixed(2))} min={-TOP} max={TOP} says={`real part ${dec(z[0])}, imaginary part ${dec(z[1])}`} kind="b" label="The exponent z" move={(u, v) => put((u - TX) / SX, (CY - v) / SY)} nudge={(d, up) => (up ? put(z[0], z[1] + d / 10, false) : put(z[0] + d / 10, z[1], false))} />
        </svg>
        <Said tall="14em">
          <p className="big">
            {hit >= 0 ? `Here e to the z is ${GOALS[goal].name}.` : `Length ${dec(Math.hypot(...value))}, angle ${dec(z[1])} (${dec((z[1] * 180) / Math.PI, 1)}°).`}
          </p>
          <p>
            <i>z</i> ≈ {dec(z[0])} {z[1] < 0 ? "−" : "+"} {dec(Math.abs(z[1]))}
            <i>i</i>. {z[1] !== 0 ? "From 1 the way goes " : z[0] === 0 ? "The way does not leave 1." : "From 1 the way goes straight, without turning."}
            {z[1] === 0 ? "" : rounds < 1 - 1e-9 ? "a part of a round" : rounds < 1 + 1e-9 ? "once round 0" : "once round 0 and a part more"}
            {z[1] < 0 ? ", to the right." : z[1] > 0 ? ", to the left." : ""}
          </p>
          <p>
            {found.length === 0
              ? "Nothing found yet."
              : found.length < all.length
                ? `Found: ${found.length}. There are more in this piece of the plane.`
                : `All ${all.length} that stand in this piece. Measure how far one is from the next.`}
          </p>
        </Said>
      </div>
    </>
  );
}
