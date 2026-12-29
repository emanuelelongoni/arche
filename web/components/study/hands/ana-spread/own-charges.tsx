"use client";

import { useRef, useState } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { One, Pull, Say, back, scale } from "../ana-ends/draw";
import { equal, forces, mean, rest, shadows } from "./charges";

const X = scale(-1, 1, 60, 540);
const PX = back(-1, 1, 60, 540);
const LINE = 290;
const WAYS = [equal, shadows, rest];
const near = (a: number[], b: number[]) => a.every((v, i) => Math.abs(v - b[i]) < 1e-9);

/** Charges on a segment that push each other away: at equal distances, as shadows of a circle, at rest, or as the reader likes. */
export default function OwnCharges() {
  const [x, put] = useState(() => equal(7));
  const svg = useRef<SVGSVGElement>(null);
  const n = x.length;
  const f = forces(x);
  const way = WAYS.findIndex((w) => near(w(n), x));
  const best = mean(rest(n));
  const [here, push] = [mean(x), Math.max(...f.slice(1, -1).map(Math.abs))];
  const calm = push < 1e-6;
  const long = (v: number) => Math.sign(v) * Math.min(70, Math.abs(v) * (90 / n));
  return (
    <>
      <p>Equal charges on a segment push each other away. The two outer ones sit at the ends. Move the others.</p>
      <Choose names={["at equal distances", "the shadows of a circle", "let them go"]} at={way} on={(i) => put(WAYS[i](n))} label="Where the charges are" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 350" className="art" role="group" aria-label={`${n} charges on a segment`}>
          <path className="axis" d={`M60 ${LINE}H540`} />
          <path className="guide" d={`M60 ${LINE}A240 240 0 0 1 540 ${LINE}`} />
          {x.map((v, i) => {
            const high = LINE - 240 * Math.sqrt(Math.max(0, 1 - v * v));
            return (
              <g key={i}>
                <path className="guide" d={`M${X(v).toFixed(1)} ${LINE}V${high.toFixed(1)}`} />
                <circle cx={X(v).toFixed(1)} cy={high.toFixed(1)} r={5} className="dot-a" />
                {i > 0 && i < n - 1 && Math.abs(long(f[i])) > 1.5 && <path className="pl-force" d={`M${X(v).toFixed(1)} ${LINE + 26}h${long(f[i]).toFixed(1)}m${(-8 * Math.sign(f[i])).toFixed(0)} -6l${(8 * Math.sign(f[i])).toFixed(0)} 6l${(-8 * Math.sign(f[i])).toFixed(0)} 6`} />}
                {i > 0 && i < n - 1 ? (
                  <One svg={svg} along="x" x={X(v)} y={LINE} v={v} lo={Math.ceil((x[i - 1] + 0.02) * 100) / 100} hi={Math.floor((x[i + 1] - 0.02) * 100) / 100} step={0.01} to={PX} kind="b" label={`Charge number ${i + 1}`} on={(to) => put(x.map((o, j) => (j === i ? to : o)))} />
                ) : (
                  <circle cx={X(v).toFixed(1)} cy={LINE} r={8} className="dot-a" />
                )}
              </g>
            );
          })}
        </svg>
        <Say tall="15em">
          <p className="big">{calm ? "Now nothing pushes any more." : way === 1 ? "Nearly the best." : "They are not at rest."}</p>
          <p>
            The geometric mean of all distances is {dec(here, 4)}. {calm ? `This is the place where your ${n} charges stay.` : `When they are let go, it becomes ${dec(best, 4)}.`}
          </p>
          <p>
            {calm
              ? n === 3
                ? "The middle one is pushed as much from the left as from the right."
                : "Look at the points above them on the half circle: their distances are not quite equal, but nearly."
              : way === 1
                ? "The points on the half circle have equal distances. Let their shadows go, and they move only a little."
                : "The arrows show in which direction each charge is pushed."}
          </p>
        </Say>
      </div>
      <Pull name="How many charges" says={`${n} charges`} value={n} min={3} max={14} step={1} on={(m) => put((WAYS[way] ?? equal)(m))} />
    </>
  );
}
