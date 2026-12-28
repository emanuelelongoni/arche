"use client";

import { useRef, type CSSProperties } from "react";
import { Grip, kept } from "../kit";
import { dec } from "../numbers";
import { shares, slack, type Sides } from "./walkers";
import "./lozenges.css";

type Spot = { x: number; y: number };
const own = kept<Spot & { seen: Spot[] }>({ x: 0.2, y: 0.6, seen: [] });
const KINDS = ["upright", "falling", "rising"];
const H = Math.sqrt(3) / 2;
/** Where the middles of the sides lie, seen from the centre, for one side of each pair. */
const TO: [number, number][] = [[1, 0], [0.5, H], [0.5, -H]];
const ONE = 165;
const X = (x: number) => +(210 + ONE * x).toFixed(1);
const Y = (y: number) => +(210 - ONE * y).toFixed(1);
const EDGE = `M${[0, 1, 2, 3, 4, 5].map((k) => `${X((2 / Math.sqrt(3)) * Math.cos((Math.PI * (2 * k + 1)) / 6))} ${Y((2 / Math.sqrt(3)) * Math.sin((Math.PI * (2 * k + 1)) / 6))}`).join("L")}Z`;
/** Whether there is a triangle for the point, up to rounding. */
const fits = (u: Sides) => slack(u) > 1e-9;
const off = ({ x, y }: Spot) => TO.map(([p, q]) => p * x + q * y);
const word = (v: number, plus: string, minus: string) => `${dec(Math.abs(v), 2)} ${v < 0 ? minus : plus}`;

/** A point in the regular hexagon, the triangle that belongs to it, and the proportions of the three kinds near it. */
export default function Triangle() {
  const { x, y, seen } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const put = (p: number, q: number) => {
    const far = Math.max(...off({ x: p, y: q }).map(Math.abs));
    const k = far > 0.98 ? 0.98 / far : 1;
    const to = { x: p * k, y: q * k };
    const here = { x: Math.round(to.x * 25) / 25, y: Math.round(to.y * 25) / 25 };
    const known = seen.some((s) => s.x === here.x && s.y === here.y) || Math.max(...off(here).map(Math.abs)) > 0.99;
    own.set({ ...to, seen: known ? seen : [...seen, here] });
  };
  const h = off({ x, y });
  const u = h.map((v) => 1 - v * v) as Sides;
  const p = shares(u);
  const whole = fits(u);
  const [first, second] = p.map((v) => Math.round(1000 * v));
  const of1000 = [first, second, 1000 - first - second];
  const winner = p.indexOf(Math.max(...p));
  return (
    <>
      <p>Move the point. It leaves a mark: green where the three lengths form a triangle, orange where they do not.</p>
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 420 420" className="art art--square" role="group" aria-label="A regular hexagon with a point, and its distances from the three pairs of opposite sides">
          <path className="loz-edge" d={EDGE} />
          {seen.map((s) => (
            <circle key={`${s.x} ${s.y}`} className={fits(off(s).map((v) => 1 - v * v) as Sides) ? "loz-seen" : "loz-seen loz-seen--out"} cx={X(s.x)} cy={Y(s.y)} r={3.2} />
          ))}
          {TO.map(([a, b], i) => (
            <path key={i} className={`loz-way loz-side-${i}`} d={`M${X(x + a * (1 - h[i]))} ${Y(y + b * (1 - h[i]))}L${X(x - a * (1 + h[i]))} ${Y(y - b * (1 + h[i]))}`} />
          ))}
          <Grip svg={svg} x={X(x)} y={Y(y)} now={Math.round(100 * Math.hypot(x, y))} min={0} max={115} says={`${word(x, "right", "left")}, ${word(y, "up", "down")} of the centre`} kind="a" label="Point in the hexagon" move={(a, b) => put((a - 210) / ONE, (210 - b) / ONE)} nudge={(d, upright) => (upright ? put(x, y + d * 0.04) : put(x + d * 0.04, y))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "21em" } as CSSProperties}>
          <Sides3 u={u} />
          <div className="loz-bar" aria-hidden="true">
            {p.map((v, i) => (
              <span key={i} className={`loz-${i}`} style={{ width: `${(100 * v).toFixed(1)}%` }} />
            ))}
          </div>
          {whole ? (
            <p>
              In nearly every tiling of a very large hexagon, of 1000 lozenges near this point about{" "}
              {of1000.map((v, i) => (
                <span key={i}>
                  {i > 0 && (i === 2 ? " and " : ", ")}
                  <span className={`loz-key loz-${i}`} />
                  {v} are {KINDS[i]}
                </span>
              ))}
              . Each number is the angle opposite to the side of this colour, in thousandths of 180°.
            </p>
          ) : (
            <p>
              One length is {slack(u) < -1e-9 ? "greater than" : "equal to"} the sum of the other two. In nearly every tiling of a very large hexagon nearly all lozenges near this point are <span className={`loz-key loz-${winner}`} />
              {KINDS[winner]}.
            </p>
          )}
        </div>
      </div>
    </>
  );
}

/** The three lengths put end to end. If they form no triangle, they lie flat, and the ends do not meet. */
function Sides3({ u }: { u: Sides }) {
  const l = u.map(Math.sqrt);
  const p = shares(u).map((v) => v * Math.PI);
  const k = 150;
  // The first side lies on the ground. The second begins at its left end, the third at its right end.
  const x0 = 210 - (k * l[0]) / 2;
  const x1 = 210 + (k * l[0]) / 2;
  const lift = fits(u) ? 0 : 7;
  const top = [x0 + k * l[1] * Math.cos(p[2]), 160 - lift - k * l[1] * Math.sin(p[2])];
  const other = [x1 - k * l[2] * Math.cos(p[1]), 160 - lift - k * l[2] * Math.sin(p[1])];
  const n = (v: number) => +v.toFixed(1);
  return (
    <svg viewBox="0 0 420 176" className="art art--square" role="img" aria-label={`Three lengths, ${l.map((v) => dec(v, 2)).join(", ")}`}>
      <path className="loz-side loz-side-0" d={`M${n(x0)} 160H${n(x1)}`} />
      <path className="loz-side loz-side-1" d={`M${n(x0)} ${160 - lift}L${n(top[0])} ${n(top[1])}`} />
      <path className="loz-side loz-side-2" d={`M${n(x1)} ${160 - lift}L${n(other[0])} ${n(other[1])}`} />
    </svg>
  );
}
