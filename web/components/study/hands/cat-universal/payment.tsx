"use client";

import { useState } from "react";
import { divisors, spot } from "../cat-iso/orders";
import { Choose, Scrub } from "../kit";
import { listed, toggled } from "../set-maps/words";
import { lowest, solutions } from "./best";
import "./payment.css";

const ALL = divisors(60);
const COINS = [
  { name: "6, 10, 30 and 60", allowed: [6, 10, 30, 60], p: 2 },
  { name: "with 2 as well", allowed: [2, 6, 10, 30, 60], p: 2 },
  { name: "1, 5, 15 and 60", allowed: [1, 5, 15, 60], p: 3 },
  { name: "4 and 12", allowed: [4, 12], p: 5 },
];
const at = (d: number) => {
  const [x, y] = spot(60, d);
  return [Math.round(220 + (x - 0.1) * 92), 400 - y * 88];
};
const covers = (a: number, b: number) => b !== a && b % a === 0 && !ALL.some((c) => c !== a && c !== b && c % a === 0 && b % c === 0);

/** The numbers that divide 60, ordered by "divides"; the reader allows some, and asks for the best payment for p. */
export default function Payment() {
  const [{ allowed, p }, set] = useState({ allowed: COINS[0].allowed, p: COINS[0].p });
  const all = solutions(p, allowed);
  const low = lowest(all);
  const best = low.length === 1 ? low[0] : 0;
  return (
    <>
      <p>
        The numbers that divide 60. Here “lies above” means “is a multiple of”. Press a number to allow it or to forbid it. To be paid: p = <Scrub value={ALL.indexOf(p)} min={0} max={ALL.length - 1} px={20} label="The number to be paid" show={(i) => ALL[i]} on={(i) => set({ allowed, p: ALL[i] })} />.
      </p>
      <Choose names={COINS.map((c) => c.name)} at={COINS.findIndex((c) => c.allowed.join() === allowed.join())} on={(i) => set({ allowed: COINS[i].allowed, p: COINS[i].p })} label="What is allowed" />
      <div className="duo">
        <svg viewBox="0 0 440 440" className="art art--square payment" role="group" aria-label="The divisors of 60, larger ones above">
          {ALL.flatMap((a) => ALL.filter((b) => covers(a, b)).map((b) => <path key={`${a},${b}`} data-way={(a % p === 0 && all.some((x) => x % b === 0)) || undefined} d={`M${at(a).join(" ")}L${at(b).join(" ")}`} />))}
          {ALL.map((d) => (
            <g
              key={d}
              transform={`translate(${at(d).join(" ")})`}
              role="button"
              tabIndex={0}
              aria-pressed={allowed.includes(d)}
              aria-label={`${d}`}
              data-allowed={allowed.includes(d) || undefined}
              data-low={low.includes(d) || undefined}
              data-p={d === p || undefined}
              onClick={() => set({ allowed: toggled(allowed, d), p })}
              onKeyDown={(e) => {
                if (e.key !== "Enter" && e.key !== " ") return;
                e.preventDefault();
                set({ allowed: toggled(allowed, d), p });
              }}
            >
              <circle r={27} className="ring" />
              <circle r={21} className="coin" />
              <text y={6.5}>{d}</text>
            </g>
          ))}
        </svg>
        <div className="duo__say" style={{ "--say": "14em" } as React.CSSProperties} aria-live="polite">
          <p className="big">{best ? `The best payment for ${p} is ${best}.` : all.length ? "No payment is the best." : `${p} cannot be paid at all.`}</p>
          <p>
            {best
              ? all.length > 1
                ? `The solutions are ${listed(all)}, and all of them are multiples of ${best}. Everybody who pays has gone through ${best}.`
                : `It is the only solution, so all solutions lie above it.`
              : all.length
                ? `The solutions are ${listed(all)}. ${listed(low)} lie above no other solution, and ${low.length === 2 ? "neither lies below the other" : "none of them lies below another"}. Nothing that is allowed lies above ${p} and below all solutions.`
                : `No allowed number is a multiple of ${p}. ${allowed.length ? "Allow one." : "You have forbidden everything."}`}
          </p>
          <p className="lab">Dark: allowed. A ring: p. Orange: the solutions that lie above no other.</p>
        </div>
      </div>
    </>
  );
}
