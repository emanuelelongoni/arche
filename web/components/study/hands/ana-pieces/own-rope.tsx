"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { calculated, LOADS, polygon } from "./line";

const X = (x: number) => 20 + x * 520;
const FINE = Array.from({ length: 201 }, (_, i) => i / 200);
const FIRST: number[][] = [[], [0.5], [0.3, 0.7], [0.1, 0.3, 0.7], [0.1, 0.3, 0.55, 0.8]];

/** The reader's own load and corners: the true string and the calculated polygon. */
export default function OwnRope() {
  const [load, setLoad] = useState(0);
  const [corners, setCorners] = useState([0.3, 0.7]);
  const svg = useRef<SVGSVGElement>(null);
  const { f, u } = LOADS[load];
  const at = [0, ...corners, 1];
  const U = calculated(f, at);
  const high = Math.max(...FINE.map((x) => Math.abs(u(x))));
  const base = load === 3 ? 150 : 250;
  const Y = (v: number) => Math.round((base - (v / high) * (load === 3 ? 115 : 205)) * 10) / 10;
  const gap = FINE.reduce((a, x) => (Math.abs(u(x) - polygon(at, U, x)) > Math.abs(u(a) - polygon(at, U, a)) ? x : a));
  const wrong = Math.abs(u(gap) - polygon(at, U, gap));
  const long = Math.max(...at.slice(1).map((x, i) => x - at[i]));
  const flat = U.every((v) => Math.abs(v) < 1e-6);
  const put = (i: number, x: number) => setCorners(corners.map((c, k) => (k === i ? Math.round(clamp(x, (corners[i - 1] ?? 0) + 0.05, (corners[i + 1] ?? 1) - 0.05) * 100) / 100 : c)));
  return (
    <>
      <Choose names={LOADS.map((l) => l.name)} at={load} on={setLoad} label="The load" />
      <p>
        Calculate with <Scrub value={corners.length} min={1} max={4} px={30} label="Number of corners" on={(n) => setCorners(FIRST[n])} /> {corners.length === 1 ? "corner" : "corners"}, and pull {corners.length === 1 ? "it" : "them"} to the left or to the right.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 560 290" className="art" role="group" aria-label="The true string and the calculated polygon">
          <path className="axis" d={`M8 ${base}H552`} />
          <path className="goal" d={`M${FINE.map((x) => `${X(x).toFixed(1)} ${Y(u(x))}`).join("L")}`} />
          <path className="gap" d={`M${X(gap).toFixed(1)} ${Y(u(gap))}V${Y(polygon(at, U, gap))}`} />
          <path className="hop hop-b" d={`M${at.map((x, i) => `${X(x).toFixed(1)} ${Y(U[i])}`).join("L")}`} style={{ strokeWidth: 2.6 }} />
          {[0, 1].map((x) => (
            <circle key={x} cx={X(x)} cy={base} r={5} style={{ fill: "var(--ink)" }} />
          ))}
          {corners.map((x, i) => (
            <Grip key={i} svg={svg} x={X(x)} y={Y(U[i + 1])} now={x} min={0} max={1} kind="a" label={`Corner ${i + 1}`} move={(px) => put(i, (px - 20) / 520)} nudge={(d) => put(i, x + d / 100)} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{flat ? "The polygon is flat, and right at its corner." : corners.length === 1 ? "The corner lies on the string." : "All corners lie on the string."}</p>
          <p>
            {corners.length === 1 ? "The calculated height is" : "The calculated heights are"} {U.slice(1, -1).map((v) => dec(v, 4)).join(", ")}.{flat && " To the question of this one tent the load gives the answer 0."}
          </p>
          <p>
            The largest gap is {dec(wrong, 4)}, at the place {dec(gap)}.{" "}
            {load === 0 ? `It is in a longest piece. This one has the length ${dec(long)}, and the gap is an eighth of its square.` : "Here the load decides too in which piece the gap is largest."}
          </p>
        </div>
      </div>
    </>
  );
}
