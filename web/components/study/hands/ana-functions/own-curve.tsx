"use client";

import { useMemo, useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { average, greatestGap, polygon, through } from "./imitate";
import "./functions.css";

/** The curve is one for the whole page: seven heights in tenths, straight in between. */
const GIVEN = [
  { name: "a lonely peak", h: [2, 2, 2, 9, 2, 2, 2] },
  { name: "a gentle arch", h: [1, 4, 6, 7, 6, 4, 1] },
  { name: "up and down", h: [1, 8, 2, 7, 3, 9, 4] },
  { name: "a straight line", h: [2, 3, 4, 5, 6, 7, 8] },
];
const own = kept({ h: GIVEN[0].h, m: 7, n: 10 });
const TOSSES = [1, 2, 4, 7, 10, 20, 40, 70, 100, 200, 400];
const [L, R, FLOOR, TOP] = [30, 446, 290, 90];
const X = (x: number) => L + x * (R - L);
const Y = (v: number) => FLOOR - v * (FLOOR - TOP);

/** The reader's own curve, and a polynomial that goes through its points or is an average over tosses. */
export default function OwnCurve({ way = "points" }: { way?: "points" | "tosses" }) {
  const { h, m, n } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const points = way === "points";
  const { path, gap, at } = useMemo(() => {
    const heights = h.map((v) => v / 10);
    const p = points ? through(heights, m) : average(heights, n);
    const xs = Array.from({ length: 301 }, (_, i) => i / 300);
    return { path: xs.map((x) => `${X(x).toFixed(1)} ${clamp(Y(p(x)), -400, 800).toFixed(1)}`).join("L"), ...greatestGap(heights, p) };
  }, [h, m, n, points]);
  const lift = (i: number, v: number) => own.set({ h: h.map((w, k) => (k === i ? clamp(Math.round(v), 0, 10) : w)) });
  const straight = gap < 1e-6;
  const meets = points ? Array.from({ length: m }, (_, j) => j / (m - 1)) : [];
  const where = at < 0.2 || at > 0.8 ? "near an end" : "in the middle part";
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.h.every((v, i) => v === h[i]))} on={(i) => own.set({ h: GIVEN[i].h })} label="A curve to begin with" />
      <p>
        {points ? (
          <>
            The polynomial goes through <Scrub value={m} min={2} max={19} px={16} label="Through how many points the polynomial goes" on={(v) => own.set({ m: v })} /> points of your curve in equal steps.
          </>
        ) : (
          <>
            The polynomial is the average payment for{" "}
            <Scrub value={TOSSES.indexOf(n)} min={0} max={TOSSES.length - 1} px={22} label="How many tosses" show={(i) => `${TOSSES[i]} ${TOSSES[i] === 1 ? "toss" : "tosses"}`} on={(i) => own.set({ n: TOSSES[i] })} />.
          </>
        )}
      </p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 370" className="art art--square" role="group" aria-label={`Your curve with the heights ${h.map((v) => dec(v / 10, 1)).join(", ")} in equal steps, and the polynomial that imitates it`}>
          <svg x="0" y="0" width="460" height="370" viewBox="0 0 460 370">
            <path className="axis" d={`M${L} ${FLOOR}H${R}`} />
            <path className="af-pale" d={`M${h.map((v, i) => `${X(i / 6).toFixed(1)} ${Y(v / 10)}`).join("L")}`} />
            <path className="af-other" d={`M${path}`} />
            {meets.map((x) => (
              <circle key={x} cx={X(x).toFixed(1)} cy={Y(polygon(h, x) / 10).toFixed(1)} r={4} className="af-full--b" />
            ))}
          </svg>
          <text x={X(0)} y={FLOOR + 28}>
            0
          </text>
          <text x={X(1)} y={FLOOR + 28}>
            1
          </text>
          {h.map((v, i) => (
            <Grip key={i} svg={svg} x={X(i / 6)} y={Y(v / 10)} now={v / 10} min={0} max={1} kind="a" label={`The height of your curve at ${i === 0 ? "0" : i === 6 ? "1" : `${i} sixths`}`} move={(_, y) => lift(i, ((FLOOR - y) / (FLOOR - TOP)) * 10)} nudge={(d) => lift(i, v + d)} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{straight ? "Your curve is a line, and the polynomial is this line." : gap >= 0.005 ? `The greatest gap is about ${gap >= 10 ? dec(gap, 0) : dec(gap)}, ${where}.` : "The greatest gap is less than about 0.005."}</p>
          <p>
            {straight
              ? "Pull one of the points away from it."
              : points
                ? m === 7
                  ? "It meets all seven points that you can pull, and between them it goes its own way."
                  : gap > 1
                    ? "It hits every point it was told to hit, and between them it leaves the whole height of the drawing behind."
                    : "It hits every point it was told to hit. Look at what it does between them."
                : "It stays between the least and the greatest height of your curve. At the two ends it is exact, and it rounds the corners off."}
          </p>
        </div>
      </div>
    </>
  );
}
