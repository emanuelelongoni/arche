"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { offer } from "./shop";
import "./cont.css";

const [C, U] = [230, 100];
/** Some points of the graph, with denominators up to 5. */
const DUST = (() => {
  const seen = new Map<string, [number, number]>();
  for (let d = 1; d <= 5; d++)
    for (let r = -2 * d; r <= 2 * d; r++)
      for (let s = -3 * d; s <= 3 * d; s++) {
        const [x, y] = [r / d + (s / d) * Math.SQRT2, r / d];
        if (Math.abs(x) <= 2) seen.set(`${x.toFixed(6)}|${y.toFixed(6)}`, [x, y]);
      }
  return [...seen.values()].map(([x, y]) => `M${(C + x * U).toFixed(1)} ${(C - y * U).toFixed(1)}h0`).join("");
})();
const Over = ({ n, d }: { n: number; d: number }) => (
  <>
    {n < 0 && "−"}
    {n % d === 0 ? Math.abs(n / d) : <span className="fr"><sup>{Math.abs(n)}</sup>⁄<sub>{d}</sub></span>}
  </>
);

/** Name an amount and a price: the wild shop sells nearly this amount for nearly this price. */
export default function Wild() {
  const [[x, y], set] = useState<[number, number]>([1.5, -1.2]);
  const [fine, setFine] = useState(1);
  const svg = useRef<SVGSVGElement>(null);
  const o = offer(x, y, 10 ** (fine + 1));
  const n = fine + 3;
  const put = (a: number, b: number) => set([clamp(Math.round(a * 10) / 10, -2, 2), clamp(Math.round(b * 10) / 10, -2, 2)]);
  return (
    <>
      <p>Pull the point to an amount and a price that you would like. How close shall the shop come?</p>
      <Choose names={["to a tenth", "to a hundredth", "to a thousandth"]} at={fine} on={setFine} label="How close" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label="Amounts to the right, prices upwards, with some points of the graph">
          <path className="axis" d={`M20 ${C}H440M${C} 20V440`} />
          <path className="dust" d={DUST} />
          <path className="goal" d={`M${C - 2 * U} ${C + 2 * U}L${C + 2 * U} ${C - 2 * U}`} />
          <path className="guide" d={`M${C + x * U} ${C}V${C - y * U}H${C}`} />
          <text x={432} y={C + 24}>
            amount
          </text>
          <text x={C + 10} y={28} data-start="">
            price
          </text>
          <Grip svg={svg} x={C + x * U} y={C - y * U} now={x} min={-2} max={2} says={`amount ${dec(x, 1)}, price ${dec(y, 1)}`} kind="b" label="The amount and the price that you want" move={(px, py) => put((px - C) / U, (C - py) / U)} nudge={(d, upright) => (upright ? put(x, y + d / 10) : put(x + d / 10, y))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p>
            You want the amount {dec(x, 1)} for the price {dec(y, 1)}.
          </p>
          <p className="big">
            Take <Over n={o.r} d={o.d} /> {o.s < 0 ? "−" : "+"} <Over n={Math.abs(o.s)} d={o.d} /> · √2.
          </p>
          <p>
            This amount is about {dec(o.amount, n)}, and it costs exactly <Over n={o.r} d={o.d} /> = {dec(o.price, fine + 1)}.
          </p>
          <p>{Math.abs(x - y) < 0.05 ? "This is a price that a calm shop would ask as well. Now pull the point away from the line." : `In a calm shop, where 1 costs 1, amounts near ${dec(x, 1)} cost about ${dec(x, 1)}.`}</p>
        </div>
      </div>
    </>
  );
}
