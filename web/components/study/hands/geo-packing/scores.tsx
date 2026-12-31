"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { BallHeap } from "./ball-heap";
import { moved, own } from "./own";
import { BEHIND, MEAN, SELF, pairs, row, score, total } from "./sphere";

const X = (t: number) => 20 + (t + 1) * 230;
const Y = (v: number) => 268 - v * 0.7;
const TOP = 340;
const CURVE = Array.from({ length: 401 }, (_, i) => -1 + i / 200)
  .filter((t) => score(t) <= TOP)
  .map((t) => `${X(t).toFixed(1)} ${Y(score(t)).toFixed(1)}`)
  .join("L");
const whole = (v: number) => dec(v, 0);

/** What one of the reader's balls sees of the others, scored by the polynomial. */
export default function Scores() {
  const { far, thirteen } = own.use();
  const [many, setMany] = useState(0);
  const [chosen, choose] = useState(0);
  const [view, turn] = useState({ yaw: 24, tilt: 16 });
  const points = many ? thirteen : moved(far);
  const i = Math.min(chosen, points.length - 1);
  const r = row(points, i);
  const fits = !pairs(points);
  const c = points.map((p) => p[0] * points[i][0] + p[1] * points[i][1] + p[2] * points[i][2]);
  const all = total(points);
  const least = MEAN * points.length ** 2;
  return (
    <>
      <Choose names={["your twelve", "your thirteen"]} at={many} on={setMany} label="Which balls" />
      <div className="duo duo--even">
        <BallHeap points={points} kinds={c.map((t, j) => (j === i ? "own" : t < BEHIND ? "behind" : "outer"))} view={view} turn={turn} pick={choose} label={`${points.length} balls, ball ${i + 1} is chosen`} />
        <svg viewBox="0 0 500 330" className="art scores" role="img" aria-label="The score against the scalar product, with the other balls marked">
          <rect className="zone" x={X(-1)} y={20} width={X(BEHIND) - X(-1)} height={278} />
          <path className="axis" d={`M${X(-1)} ${Y(0)}H${X(1)}`} />
          <path className="guide" d={`M${X(0.5)} 62V${Y(-30)}`} />
          <path className="curve" d={`M${CURVE}`} />
          {r.products.map((t, k) => (
            <circle key={k} cx={X(t).toFixed(1)} cy={Y(Math.min(TOP, score(t))).toFixed(1)} r={7} className={t < BEHIND ? "dot-b" : "dot-a"} />
          ))}
          {[-1, 0, 0.5, 1].map((t) => (
            <text key={t} x={X(t)} y={318}>
              {t === 0.5 ? "½" : dec(t, 0)}
            </text>
          ))}
          <text x={X(0.7)} y={36} style={{ textAnchor: "end" }}>
            up to {SELF} at 1
          </text>
          <text x={X(-1) + 8} y={36} data-start="">
            behind
          </text>
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">
          {SELF} for itself, {r.count ? `${whole(r.behind)} from the ${r.count === 1 ? "ball" : `${r.count} balls`} behind it` : "nothing from behind"}, {whole(Math.round(r.all) - SELF - Math.round(r.behind))} from the rest: {whole(r.all)}.
        </p>
        <p>
          {fits ? `No two balls overlap, so no row reaches ${MEAN * 13}.` : `Some balls overlap, so a row may well reach ${MEAN * 13}.`} All {points.length} rows together make {whole(all)}. Whatever the places, they make at least {MEAN} · {points.length}² = {least}. Choose another ball in front, or turn the whole.
        </p>
      </div>
    </>
  );
}
