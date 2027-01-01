"use client";

import { useRef, useState } from "react";
import { Choose, Grip, signed } from "../kit";
import { clamp, dec } from "../numbers";
import { rootOf, side, upTo, type Pair } from "./counting";
import "./orders.css";

const TOP = 5;
const C = 290;
const at = (v: number) => C + v * 50;
const PLACES: { name: string; x: Pair }[] = [
  { name: "√2", x: [0, 1] },
  { name: "3 + 2√2", x: [3, 2] },
  { name: "3 + √2", x: [3, 1] },
  { name: "2 − 2√2", x: [2, -2] },
];
const root2 = (b: number) => (Math.abs(b) === 1 ? "√2" : `${Math.abs(b)}√2`);
/** a + b√2 as one writes it. */
const written = ([a, b]: Pair) => (!b ? signed(a) : !a ? (b < 0 ? "−" : "") + root2(b) : `${signed(a)} ${b < 0 ? "−" : "+"} ${root2(b)}`);

/** One number a + b√2 in the two orders, and among the squares. */
export default function Orders() {
  const svg = useRef<SVGSVGElement>(null);
  const [x, set] = useState<Pair>([0, 1]);
  const [a, b] = x;
  const put = (p: number, q: number) => set([clamp(Math.round(p), -TOP, TOP), clamp(Math.round(q), -TOP, TOP)]);
  const [one, two] = [side(a, b), side(a, -b)];
  const r = rootOf(a, b);
  const now = a + b * Math.SQRT2;
  const sort = (s: number) => (s > 0 ? "positive" : s < 0 ? "negative" : "0");
  const e = 5.4 * 50;
  return (
    <>
      <Choose names={PLACES.map((p) => p.name)} at={PLACES.findIndex(({ x: [p, q] }) => p === a && q === b)} on={(i) => set(PLACES[i].x)} label="A number" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 580 580" className="art art--square halves" role="group" aria-label="The numbers a + b√2, to the right a, upwards b">
          <path className="usual" d={`M${C - e} ${C - e / Math.SQRT2}L${C + e} ${C + e / Math.SQRT2}V${C - e}H${C - e}Z`} />
          <path className="other" d={`M${C - e} ${C + e / Math.SQRT2}L${C + e} ${C - e / Math.SQRT2}V${C + e}H${C - e}Z`} />
          {upTo((2 * TOP + 1) ** 2).map((i) => {
            const [p, q] = [(i % (2 * TOP + 1)) - TOP, Math.floor(i / (2 * TOP + 1)) - TOP];
            const square = rootOf(p, q) !== null;
            return <circle key={i} cx={at(p)} cy={at(-q)} r={square ? 8 : 3} className={square ? "square" : "knot"} />;
          })}
          <Grip svg={svg} x={at(a)} y={at(-b)} now={Number(now.toFixed(2))} says={written(x)} kind="a" label="The number" move={(px, py) => put((px - C) / 50, (C - py) / 50)} nudge={(d, up) => (up ? put(a, b + d) : put(a + d, b))} />
        </svg>
        <div className="duo__say" style={{ "--say": "17em" } as React.CSSProperties} aria-live="polite">
          <p className="big">{written(x)}</p>
          <p>
            {a || b
              ? one === two
                ? `is ${sort(one)} in both orders.`
                : `is ${sort(one)} in the usual order, and ${sort(two)} in the other one.`
              : "is 0 in every order."}{" "}
            {b !== 0 && `Its partner is ${written([a, -b])}.`}
          </p>
          <p>
            {!a && !b
              ? "It is the only number here that is neither positive nor negative."
              : r
                ? `It is the square of ${written(r)}. So it had to be positive in both.`
                : one > 0 && two > 0
                  ? "It is no square in this small world, though both orders would allow it."
                  : "So it is no square in this small world, for a square is not negative in any order."}{" "}
            {(a !== 0 || b !== 0) && !r && (one > 0 ? `Among the real numbers it is one: its root is about ${dec(Math.sqrt(now))}.` : "Among the real numbers it is no square either, because it is negative there.")}
          </p>
          <p className="lab">Shaded green: positive in the usual order. Orange: positive in the other. Large points: the squares of this world.</p>
        </div>
      </div>
    </>
  );
}
