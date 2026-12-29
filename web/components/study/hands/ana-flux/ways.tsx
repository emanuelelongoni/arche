"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { Said, round } from "../ana-shared/plot";
import { FIELDS, through, work, type P } from "./fields";

const S = 90;
const [X, Y] = [(x: number) => 235 + S * x, (y: number) => 235 - S * y];
const [FROM, TO]: P[] = [[-1.8, -0.8], [1.8, -0.8]];
const put = (v: number) => clamp(Math.round(v * 20) / 20, -2.2, 2.2);
const DOTS = Array.from({ length: 81 }, (_, i) => [-2.2 + 0.55 * (i % 9), -2.2 + 0.55 * Math.floor(i / 9)]);

/** Two ways between the same two points. Does the field do the same work on both? */
export default function Ways() {
  const [k, setK] = useState(0);
  const [m, setM] = useState<P>([0, 1.2]);
  const svg = useRef<SVGSVGElement>(null);
  const field = FIELDS[k];
  const way = through(FROM, m, TO);
  const lower = through(FROM, [0, -1.6], TO);
  const near = k === 2 && Math.min(...Array.from({ length: 200 }, (_, i) => Math.hypot(...way(i / 199)))) < 0.04;
  const [mine, other] = [work(field.at, way), work(field.at, lower)];
  const path = (w: (t: number) => P) => "M" + Array.from({ length: 61 }, (_, i) => w(i / 60)).map(([x, y]) => `${round(X(x))} ${round(Y(y))}`).join("L");
  const same = Math.abs(mine - other) < 0.005;
  return (
    <>
      <Choose names={FIELDS.map((f) => f.name)} at={k} on={setK} label="The field" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 470 470" className="art art--square" role="group" aria-label="A field and two ways between two points">
          {DOTS.map(([x, y], i) => {
            const [u, v] = field.at(x, y);
            const l = Math.hypot(u, v);
            if (!(l < 8)) return null;
            const h = Math.min(0.42, 0.42 * l) / (l || 1);
            const [a, b, c, d] = [X(x), Y(y), X(x + h * u), Y(y + h * v)];
            const [e, f] = [(c - a) * 0.28, (d - b) * 0.28];
            return <path key={i} className="rl-thin" d={`M${round(a)} ${round(b)}L${round(c)} ${round(d)}M${round(c - e - f * 0.7)} ${round(d - f + e * 0.7)}L${round(c)} ${round(d)}L${round(c - e + f * 0.7)} ${round(d - f - e * 0.7)}`} />;
          })}
          {k === 2 && <circle className="rl-open" cx={X(0)} cy={Y(0)} r={6} />}
          <path className="rl-dash" d={path(lower)} />
          <path className="rl-a" fill="none" d={path(way)} />
          <circle className="rl-dot" cx={X(FROM[0])} cy={Y(FROM[1])} r={5} />
          <circle className="rl-dot" cx={X(TO[0])} cy={Y(TO[1])} r={5} />
          <Grip svg={svg} x={X(m[0])} y={Y(m[1])} now={m[1]} min={-2.2} max={2.2} says={`${m[0]} to the right and ${m[1]} up`} kind="b" label="The middle of the way" move={(x, y) => setM([put((x - 235) / S), put((235 - y) / S)])} nudge={(d, up) => setM([put(m[0] + (up ? 0 : d * 0.05)), put(m[1] + (up ? d * 0.05 : 0))])} />
        </svg>
        <Said tall="11em">
          <p className="big">{near ? "The way leads through the hole." : `The work on your way is ${mine.toFixed(2)}.`}</p>
          <p>On the dashed way it is {other.toFixed(2)}.</p>
          <p>{near ? "The field is not defined there." : same ? "Both are the same." : k === 2 ? "The difference is one full turn, 2π = 6.28." : "The way matters."}</p>
        </Said>
      </div>
      <p className="lab">Both ways lead from the left point to the right one. Pull the orange point.</p>
    </>
  );
}
