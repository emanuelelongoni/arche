"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { TERMS, next } from "./back";
import "../top-limits/opens.css";
import "./filters.css";

const [W, MID, S] = [640, 170, 62];
const COUNT = 40;
const X = (n: number) => 40 + n * 14.5;
const Y = (v: number) => MID - v * S;

/** A point x, an open interval U around it and a stage i, all in the reader's hand: does the sequence come back into U after i, and does it stay? */
export default function OwnReturn() {
  const svg = useRef<SVGSVGElement>(null);
  const [which, pick] = useState(0);
  const [[x, e, i], put] = useState([1, 0.3, 5]);
  const s = TERMS[which];
  const [lo, hi] = [x - e, x + e];
  const back = next(which, i, lo, hi);
  const away = next(which, i, lo, hi, false);
  const to = (v: Partial<{ x: number; e: number; i: number }>) => put([clamp(Math.round((v.x ?? x) * 20) / 20, -2, 2), clamp(Math.round((v.e ?? e) * 50) / 50, 0.02, 1), clamp(Math.round(v.i ?? i), 1, COUNT)]);
  return (
    <>
      <p>A sequence:</p>
      <Choose names={TERMS.map((t) => t.name)} at={which} on={pick} label="The sequence" />
      <p>Pull the point x, the edge of the open set U around it, and the stage i.</p>
      <svg ref={svg} viewBox={`0 0 ${W} 350`} className="art art--square" role="group" aria-label="The sequence, the open set U, and the stage i">
        <rect className="strip" x={0} y={Y(hi)} width={W} height={2 * e * S} />
        <path className="axis" d={`M0 ${MID}H${W}`} />
        <path className="strip__edge" d={`M${X(i) - 7} 0V330`} />
        {Array.from({ length: COUNT }, (_, k) => k + 1).map((n) => {
          const v = s.at(n);
          if (Math.abs(v) > 2.6) return null;
          return <circle key={n} className={lo < v && v < hi ? "term" : "far-off"} opacity={n < i ? 0.3 : 1} cx={X(n)} cy={Y(v)} r={n === back ? 8 : 4.5} />;
        })}
        <Grip svg={svg} x={22} y={Y(x)} now={x} min={-2} max={2} says={dec(x)} kind="a" label="The point x" move={(_, py) => to({ x: (MID - py) / S })} nudge={(d) => to({ x: x + d / 20 })} />
        <Grip svg={svg} x={W - 14} y={Y(hi)} now={e} min={0.02} max={1} says={`${dec(e)} on both sides`} kind="b" label="The edge of U" move={(_, py) => to({ e: (MID - py) / S - x })} nudge={(d) => to({ e: e + d / 50 })} />
        <Grip svg={svg} x={X(i) - 7} y={334} now={i} min={1} max={COUNT} kind="b" label="The stage i" move={(px) => to({ i: (px - 33) / 14.5 })} nudge={(d) => to({ i: i + d })} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{back === null ? `After the stage ${i} it never comes back into U.` : away === null ? `From the stage ${i} on it is always in U.` : back === i ? `At the stage ${i} it is in U, but it will leave again.` : `After the stage ${i} it comes back into U, at the stage ${back}.`}</p>
        <p>
          {s.clusters(x)
            ? s.limit === x
              ? "This x is the limit: for every U there is a stage from which on it is always in U. Then it also comes back after every stage."
              : "This x is a cluster point: whatever U and whatever stage you name, it comes back once more. But it does not stay in every U."
            : "This x is no cluster point: for a small enough U there is a stage after which it never comes back."}
        </p>
        <p>{s.which}</p>
      </div>
    </>
  );
}
