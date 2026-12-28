"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { FAMILIES, f, outside } from "./family";
import "../top-limits/opens.css";
import "./filters.css";

const [W, LEFT, S, FLOOR] = [640, -2, 75, 250];
const X = (t: number) => (t - LEFT) * S;
const Y = (v: number) => FLOOR - 20 - v * 90;
const END = LEFT + W / S;
const curve = (a: number, b: number) => Array.from({ length: 161 }, (_, i) => a + ((b - a) * i) / 160).map((t) => `${X(t).toFixed(1)} ${Y(f(t)).toFixed(1)}`);

/** One function, one sentence, and four families: the reader names y, the size of V and a set B of the family. */
export default function OwnLimit() {
  const svg = useRef<SVGSVGElement>(null);
  const [which, pick] = useState(0);
  const [[y, e, r], put] = useState([1, 0.3, 1]);
  const family = FAMILIES[which];
  const bad = outside(which, r, y - e, y + e);
  const to = (v: Partial<{ y: number; e: number; r: number }>) =>
    put([clamp(Math.round((v.y ?? y) * 20) / 20, 0, 2.4), clamp(Math.round((v.e ?? e) * 50) / 50, 0.02, 1), clamp(Math.round((v.r ?? r) * 20) / 20, 0.05, 6)]);
  const right = (a: number, b: number) => (b > a ? `M${curve(a, b).join("L")}` : "");
  const eps = 1e-6;
  const part = which === 0 ? right(Math.max(r, eps), END) : (which > 1 ? right(-Math.min(r, 2), -eps) : "") + right(eps, r);
  const floor = which === 0 ? `M${X(r)} ${FLOOR}H${W}` : `M${X(which > 1 ? Math.max(-r, LEFT) : 0)} ${FLOOR}H${X(r)}`;
  return (
    <>
      <p>One function, and four ways to say “close enough”.</p>
      <Choose names={FAMILIES.map((g) => g.name)} at={which} on={pick} label="The family" />
      <p>
        Pull y and the edge of V at the left, and choose with r a set B of the family: {family.set}.
      </p>
      <svg ref={svg} viewBox={`0 0 ${W} 312`} className="art art--square" role="group" aria-label="The function, the set V around y, and the set B">
        <rect className="strip" x={0} y={Y(y + e)} width={W} height={2 * e * 90} />
        <path className="axis" d={`M0 ${FLOOR}H${W}`} />
        <path className="thin" d={`${right(LEFT, -eps)}${right(eps, END)}`} />
        <path className={bad === null ? "part-in" : "part-out"} d={part} />
        <path className={bad === null ? "part-in" : "part-out"} d={floor} />
        <circle className={which === 3 ? (Math.abs(f(0) - y) < e ? "dot-a" : "far-off") : "dot-a"} opacity={which === 3 ? 1 : 0.4} cx={X(0)} cy={Y(f(0))} r={5} />
        {bad !== null && <circle className="far-off" cx={clamp(X(bad), 0, W - 8)} cy={Y(f(bad))} r={7} />}
        <Grip svg={svg} x={24} y={Y(y)} now={y} min={0} max={2.4} says={dec(y)} kind="a" label="The number y" move={(_, py) => to({ y: (FLOOR - 20 - py) / 90 })} nudge={(d) => to({ y: y + d / 20 })} />
        <Grip svg={svg} x={64} y={Y(y + e)} now={e} min={0.02} max={1} says={`${dec(e)} on both sides`} kind="b" label="The edge of V" move={(_, py) => to({ e: (FLOOR - 20 - py) / 90 - y })} nudge={(d) => to({ e: e + d / 50 })} />
        <Grip svg={svg} x={X(r)} y={FLOOR} now={r} min={0.05} max={6} says={dec(r)} kind="b" label="The number r" move={(px) => to({ r: px / S + LEFT })} nudge={(d) => to({ r: r + d / 20 })} />
        <text x={X(0)} y={292}>
          0
        </text>
        <text x={X(r) + 4} y={FLOOR - 18} className="cap">
          r
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">{bad === null ? "f sends all of B into V." : `Not yet: f sends ${bad === 0 ? "0" : dec(bad)} to ${dec(f(bad))}, outside V.`}</p>
        <p>
          {family.limit === null
            ? which === 2
              ? "However small B is, it contains places on both sides of 0. On the left f comes near 0.50, on the right near 2.00. So no y is the limit along this family."
              : "Now 0 itself is in every B, so only y = f(0) = 1.25 could be the limit. It is not, and this says that f is not continuous at 0."
            : Math.abs(y - family.limit) < 1e-9
              ? `For this y there is such a B, whatever V you name. So ${dec(y)} is the limit along this family.`
              : `This y is not the limit along the family. Make V smaller, until no B will do.`}
        </p>
      </div>
    </>
  );
}
