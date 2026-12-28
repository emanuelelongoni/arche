"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { inside, point, radius, settled } from "./choice";
import "../top-limits/opens.css";
import "./filters.css";

const [W, MID, S] = [640, 150, 130];
const COUNT = 12;
const X = (n: number) => 14 + n * 46;
const Y = (v: number) => MID - v * S;
const step = (v: number, lo: number, hi: number) => clamp(Math.round(v * 20) / 20, lo, hi);

/** Points chosen from a list of open sets around 0, some of which are large again and again: from the sets themselves, or from what they have in common so far. */
export default function OwnChoice() {
  const svg = useRef<SVGSVGElement>(null);
  const [common, shrink] = useState(false);
  const [[odd, even, e], put] = useState([0.8, 0.6, 0.4]);
  const share: [number, number] = [odd, even];
  const from = settled(share, e, common);
  const to = (v: Partial<{ odd: number; even: number; e: number }>) => put([step(v.odd ?? odd, -0.95, 0.95), step(v.even ?? even, -0.95, 0.95), step(v.e ?? e, 0.05, 1)]);
  return (
    <>
      <p>
        A list of open sets around the point 0 of the line. B<sub>1</sub> goes from −1 to 1, B<sub>3</sub> is half as long, B<sub>5</sub> half as long again, and so on. But every even one goes from −1 to 1. Still every open set around 0 contains one of the list. Choose the points in
      </p>
      <Choose
        names={[
          <>
            the sets B<sub>n</sub>
          </>,
          <>
            the sets V<sub>n</sub>
          </>,
        ]}
        at={common ? 1 : 0}
        on={(i) => shrink(i === 1)}
        label="The sets to choose from"
      />
      <p>Pull the first two points. The later ones lie in their sets as these do. Pull the edge of W too, an open set around 0.</p>
      <svg ref={svg} viewBox={`0 0 ${W} 316`} className="art art--square" role="group" aria-label="The sets of the list, a point in each, and the open set W">
        <rect className="strip" x={0} y={Y(e)} width={W} height={2 * e * S} />
        <path className="axis" d={`M0 ${MID}H${W}`} />
        {Array.from({ length: COUNT }, (_, k) => k + 1).map((n) => {
          const r = radius(n, common);
          const v = point(n, share, common);
          return (
            <g key={n}>
              <path className="thin" d={`M${X(n) - 7} ${Y(r)}H${X(n) + 7}M${X(n)} ${Y(r)}V${Y(-r)}M${X(n) - 7} ${Y(-r)}H${X(n) + 7}`} />
              {n > 2 && <circle className={Math.abs(v) < e ? "term" : "far-off"} cx={X(n)} cy={Y(v)} r={5} />}
              <text x={X(n)} y={308}>
                {n}
              </text>
            </g>
          );
        })}
        <Grip svg={svg} x={X(1)} y={Y(odd)} now={odd} min={-0.95} max={0.95} says={dec(odd)} kind="a" label="The first point" move={(_, py) => to({ odd: (MID - py) / S })} nudge={(d) => to({ odd: odd + d / 20 })} />
        <Grip svg={svg} x={X(2)} y={Y(even)} now={even} min={-0.95} max={0.95} says={dec(even)} kind="a" label="The second point" move={(_, py) => to({ even: (MID - py) / S })} nudge={(d) => to({ even: even + d / 20 })} />
        <Grip svg={svg} x={W - 24} y={Y(e)} now={e} min={0.05} max={1} says={`${dec(e)} on both sides`} kind="b" label="The edge of W" move={(_, py) => to({ e: (MID - py) / S })} nudge={(d) => to({ e: e + d / 20 })} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "10.5em" } as React.CSSProperties}>
        <p className="big">{from === null ? "Again and again a point lies outside W." : from === 1 ? "All your points lie in W." : `From the place ${from} on all your points lie in W.`}</p>
        <p>
          {common ? (
            <>
              You cannot prevent it: from n = {inside(e)} on the whole set V<sub>n</sub> lies in W. It is so for every W, and the sequence converges to 0 wherever you pull the points.
            </>
          ) : even === 0 ? (
            <>This sequence converges to 0. But only because every second point is 0 itself: the large sets would have allowed any other choice.</>
          ) : from === null ? (
            <>In the large sets your points stay at {dec(even)}. The sequence does not converge to 0, though each point was chosen in its set.</>
          ) : (
            <>But make W smaller. In the large sets your points stay at {dec(even)}, so the sequence does not converge to 0.</>
          )}
        </p>
      </div>
    </>
  );
}
