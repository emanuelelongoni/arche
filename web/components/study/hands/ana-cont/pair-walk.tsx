"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { meeting, pairs, value, walking } from "./knots";
import { spot } from "./race";
import "./cont.css";

const GIVEN = [
  { name: "a hill", k: [0.1, 0.45, 0.9, 0.7, 0.3] },
  { name: "up and up", k: [0.05, 0.15, 0.5, 0.6, 0.95] },
  { name: "a small dip", k: [0.05, 0.4, 0.35, 0.7, 0.95] },
];
const [L, S, B, H] = [40, 520, 330, 290];
const X = (x: number) => L + x * S;
const Y = (y: number) => B - y * H;

/** The reader's own function, and one pair of points that walks to another. */
export default function PairWalk() {
  const [k, setK] = useState(GIVEN[0].k);
  const [t, setT] = useState(0);
  const svg = useRef<SVGSVGElement>(null);
  const { up, down, level } = pairs(k);
  const both = up && down;
  const [p, q] = both ? (up[0] < down[0] ? [up, down] : [down, up]) : [[0, 0.25] as [number, number], [0.75, 1] as [number, number]];
  const [x, y] = walking(p, q, t);
  const h = value(k, y) - value(k, x);
  const meet = both ? meeting(k, p, q) : null;
  const same = Math.abs(h) < 1e-9;
  const agree = meet !== null && same;
  const [mx, my] = meet === null ? [0, 0] : walking(p, q, meet);
  const lift = (i: number, v: number) => setK(k.map((o, j) => (j === i ? clamp(Math.round(v * 20) / 20, 0, 1) : o)));
  return (
    <>
      <p>Pull the five points, and make a continuous function without a repeated value. Then let the pair walk.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.k.join() === k.join())} on={(i) => (setK(GIVEN[i].k), setT(0))} label="A function to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 600 390" className="art art--square" role="group" aria-label={`A function with the values ${k.map((v) => dec(v, 2)).join(", ")}`}>
          <path className="axis" d={`M${X(0)} ${B + 14}H${X(1)}`} />
          <path className="hop hop-a tale" d={`M${k.map((v, i) => `${X(i / 4)} ${Y(v)}`).join("L")}`} />
          {[x, y].map((v, i) => (
            <g key={i}>
              <path className="guide" d={`M${X(v)} ${B + 14}V${Y(value(k, v))}`} />
              <circle className="found" cx={X(v)} cy={Y(value(k, v))} r={8} />
              <circle className="found" cx={X(v)} cy={B + 14} r={5} />
            </g>
          ))}
          <path className={agree ? "goal" : "guide"} d={`M${X(x)} ${Y(value(k, x))}H${X(y)}`} />
          <text x={X((x + y) / 2)} y={B + 44} className="cap">
            {same ? "level" : h > 0 ? "goes up" : "goes down"}
          </text>
          {k.map((v, i) => (
            <Grip key={i} svg={svg} x={X(i / 4)} y={Y(v)} now={v} min={0} max={1} kind="a" label={`Value ${i + 1}`} move={(_, py) => lift(i, (B - py) / H)} nudge={(d) => lift(i, v + d / 20)} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          {level ? (
            <>
              <p className="big">A value is repeated already.</p>
              <p>
                At {dec(level[0], 2)} and at {dec(level[1], 2)}, and everywhere between, the value is {dec(value(k, level[0]), 2)}.
              </p>
            </>
          ) : both ? (
            <>
              <p className="big">{agree ? "Here both have the same value." : "One pair goes up, and another goes down."}</p>
              <p>
                {agree
                  ? `At ${spot(x)} and at ${spot(y)} the function has the same value, ${spot(value(k, x))}. The pair had to pass such a moment, for the difference of the values changes its sign.`
                  : `Let the pair walk from ${dec(p[0], 2)} and ${dec(p[1], 2)} to ${dec(q[0], 2)} and ${dec(q[1], 2)}. On the way it must become level.`}
              </p>
            </>
          ) : (
            <>
              <p className="big">No value is repeated, and every pair goes {up ? "up" : "down"}.</p>
              <p>So your function goes strictly {up ? "up" : "down"}. Try to let one piece go the other way.</p>
            </>
          )}
        </div>
      </div>
      <label className="zoom">
        the pair walks
        <input type="range" min={0} max={1} step={0.01} value={t} onChange={(e) => setT(Number(e.target.value))} />
      </label>
      {meet !== null && !level && (
        <p className="hands__acts">
          <button type="button" className="drill__link" onClick={() => setT(meet)}>
            Go to the level pair, {spot(mx)} and {spot(my)}
          </button>
        </p>
      )}
    </>
  );
}
