"use client";

import { useRef } from "react";
import { Choose, Grip, kept, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { Say, W } from "./parts";
import { saw, sawSum, sawTop } from "./waves";

const own = kept({ N: 5, x: 0.1, averages: true });
const Y = (y: number) => +(236 - y * 340).toFixed(1);
/** The left drawing shows 0 ≤ x ≤ 1/4, the right one 0 ≤ 2Nx ≤ 5, but only as far as x = 1/2, where the saw has gone half its way. */
const X = (x: number) => 14 + x * 1728;
const S = (s: number) => 14 + s * 86.4;
const line = (f: (u: number) => number, x: (u: number) => number, end: number) => `M${Array.from({ length: 301 }, (_, i) => (i / 300) * end).map((u) => `${x(u).toFixed(1)} ${Y(f(u))}`).join("L")}`;

/** The saw beside its jump: a point that stays, and a hill that moves. */
export default function Jump({ show = "sums" }: { show?: "sums" | "averages" }) {
  const { N, x, ...o } = own.use();
  const averages = show === "averages" && o.averages;
  const svg = useRef<SVGSVGElement>(null);
  const [top, height] = sawTop(N, averages);
  const at = sawSum(N, x, averages);
  const put = (v: number) => own.set({ x: clamp(Math.round(v * 200) / 200, 0.005, 0.25) });
  return (
    <>
      {show === "averages" && <Choose names={["the partial sum", "the average of the partial sums"]} at={+averages} on={(i) => own.set({ averages: !!i })} label="Which sum" />}
      <p>
        <i>N</i> = <Scrub value={N} min={1} max={100} px={6} label="N" on={(n) => own.set({ N: n })} />, and a point <i>x</i> that you keep: pull the ring.
      </p>
      <div className="duo duo--even">
        <svg ref={svg} viewBox={`0 0 ${W} 260`} className="art art--square" role="group" aria-label="The saw to the right of its jump, and the sum">
          <path className="axis" d={`M14 236H${W - 14}`} />
          <path className="wv-old" d={`M${X(0)} ${Y(0.5)}L${X(0.25)} ${Y(0.25)}`} />
          <path className="wv-s" d={line((u) => sawSum(N, u, averages), X, 0.25)} />
          <path className="guide" d={`M${X(x)} 236V${Y(at)}`} />
          <Grip svg={svg} x={X(x)} y={Y(at)} now={x} min={0.005} max={0.25} says={dec(x, 3)} kind="b" label="The point x" move={(p) => put((p - 14) / 1728)} nudge={(d) => put(x + d / 200)} />
          <text x={X(0.125)} y={256}>
            0 ≤ x ≤ 0.25
          </text>
        </svg>
        <svg viewBox={`0 0 ${W} 260`} className="art art--square" role="img" aria-label="The same sum, drawn against 2Nx">
          <path className="axis" d={`M14 236H${W - 14}`} />
          <path className="wv-edge" d={`M14 ${Y(0.5)}H${W - 14}`} />
          <path className="wv-s" d={line((s) => sawSum(N, s / (2 * N), averages), S, Math.min(5, N))} />
          <text x={S(2.5)} y={256}>
            2Nx from 0 to 5{N < 5 && `, the curve only to 2Nx = ${N}, where x = 1/2`}
          </text>
        </svg>
      </div>
      <Say tall="8em">
        <p className="big">{averages ? (N === 1 ? "The average is 0 everywhere, as S₀ is." : `The highest value is ${dec(height, 3)}. It cannot come above 0.5.`) : `The highest value is ${dec(height, 3)}, at the place ${dec(top, 4)}.`}</p>
        <p>
          At your point <i>x</i> = {dec(x, 3)} the {averages ? "average" : "sum"} is {dec(at, 3)}, and the saw is {dec(saw(x), 3)}.{" "}
          {averages ? "At the jump it climbs less steeply than the partial sum does." : top > x * 1.02 ? "The top of the hill has not passed your point yet. Let N grow." : top < x * 0.98 ? "The top of the hill has already passed your point, on its way to the jump." : "The top of the hill is just there."}
        </p>
      </Say>
    </>
  );
}
