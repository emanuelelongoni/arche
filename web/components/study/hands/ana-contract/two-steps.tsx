"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { across, verdict } from "./swap";
import "./contract.css";

const GIVEN = [
  { name: "as in the text", a: 10, b: 1 },
  { name: "back after two", a: 2, b: 10 },
  { name: "back after four", a: 2, b: -10 },
  { name: "away", a: 3, b: 10 },
];
const num = (v: number) => String(Number(v.toPrecision(3))).replace("-", "−");

/** The map (x, y) -> (ay, bx) with numbers of the reader's own. One step may be bad and two together good. */
export default function TwoSteps() {
  const [{ a, b: twentieths }, set] = useState({ a: 10, b: 1 });
  const b = twentieths / 20;
  const walk = across(a, b, 6);
  const v = verdict(a, twentieths);
  const [wx, wy] = [0, 1].map((i) => Math.max(...walk.map((p) => Math.abs(p[i])), 1e-9));
  const P = ([x, y]: number[]) => [300 + (x / wx) * 250, 170 - (y / wy) * 135];
  const product = (a * twentieths) / 20;
  return (
    <>
      <p>
        Your step sends (<i>x</i>, <i>y</i>) to (<Scrub value={a} min={-20} max={20} label="The number before y" on={(n) => set({ a: n, b: twentieths })} /> · <i>y</i>, <Scrub value={twentieths} min={-20} max={20} label="The number before x, in twentieths" show={(n) => num(n / 20)} on={(n) => set({ a, b: n })} /> · <i>x</i>).
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.b === twentieths)} on={(i) => set({ a: GIVEN[i].a, b: GIVEN[i].b })} label="A step to begin with" />
      <div className="duo">
        <svg viewBox="0 0 600 340" className="art art--square" role="img" aria-label={`The walk from (1, 1): ${walk.map((p) => `(${num(p[0])}, ${num(p[1])})`).join(", ")}`}>
          <path className="axis" d="M30 170H570M300 20V320" />
          <path className="hop hop-a" d={`M${walk.map((p) => P(p).join(" ")).join("L")}`} />
          {walk.map((p, k) => (
            <circle key={k} className={k ? "dot-a" : "dot-b"} cx={P(p)[0]} cy={P(p)[1]} r={k ? 6 : 8} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">
            Two steps together multiply everything by {num(product)}.
          </p>
          <p>
            {v === "one"
              ? "Already one step is a contraction. So exactly one point stays."
              : v === "two"
                ? "One step is no contraction, but two together are. So exactly one point stays, also for one step."
                : v === "all"
                  ? `Two steps leave every point alone. And one step leaves all the points with x = ${a === 1 ? "" : a === -1 ? "−" : `${num(a)}`}y alone, infinitely many.`
                  : v === "turn"
                    ? "Two steps turn everything upside down, and after four each point is back. No number of steps is a contraction. Still only the origin stays."
                    : "No number of steps is a contraction, and the theorem says nothing. Still only the origin stays."}
          </p>
          <p>
            From (1, 1) the walk goes to {walk.slice(1, 5).map((p) => `(${num(p[0])}, ${num(p[1])})`).join(", ")}.
          </p>
        </div>
      </div>
    </>
  );
}
