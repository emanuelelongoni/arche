"use client";

import { useState, type CSSProperties, type KeyboardEvent } from "react";
import { Choose } from "../kit";
import { above, single } from "./above";
import "./halves.css";

const [C, R] = [240, 170];
const place = (part: number, r = R) => {
  const a = 2 * Math.PI * part;
  return [C + r * Math.cos(a), C - r * Math.sin(a)].map((v) => Math.round(v * 10) / 10);
};
const NAMES = ["0", "π/4", "π/2", "3π/4", "π", "5π/4", "3π/2", "7π/4"];

/** The common zeros of some functions on the circle, and what becomes of them when half the angle is admitted. */
export default function Halves() {
  const [on, put] = useState<number[]>([0, 2, 4]);
  const [k, halve] = useState(0);
  const all = above(on.map((n) => ({ n, d: 8 })), k);
  const count = all.length;
  const flip = (i: number) => put(on.includes(i) ? on.filter((j) => j !== i) : [...on, i]);
  return (
    <>
      <p>Choose the common zeros of your functions, once each, by touching the marks. All of them lie on the circle, so there are no complex ones besides. Then halve the angle.</p>
      <Choose names={["t", "t/2", "t/4", "t/8"]} at={k} on={halve} label="The angle that is admitted" />
      <div className="duo">
        <svg viewBox="0 0 480 480" className="art art--square" role="group" aria-label={`The circle of ${["t", "t/2", "t/4", "t/8"][k]} with ${count} common zeros`}>
          <circle className="axis" cx={C} cy={C} r={R} />
          {k === 0
            ? NAMES.map((name, i) => {
                const [x, y] = place(i / 8);
                const [tx, ty] = place(i / 8, R + 38);
                return (
                  <g key={i} className="hv-spot" role="button" tabIndex={0} aria-pressed={on.includes(i)} aria-label={`Zero at ${name}`} onClick={() => flip(i)} onKeyDown={(e: KeyboardEvent) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), flip(i))}>
                    <circle className="hit" cx={x} cy={y} r={26} />
                    <circle cx={x} cy={y} r={on.includes(i) ? 10 : 5} data-on={on.includes(i) || undefined} />
                    <text x={tx} y={ty + 6}>
                      {name}
                    </text>
                  </g>
                );
              })
            : all.map(({ n, d }) => {
                const [x, y] = place(n / d);
                return <circle key={`${n} ${d}`} className="dot-a" cx={x} cy={y} r={8} />;
              })}
          <text className="obj" x={C} y={C + 10}>
            {count}
          </text>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as CSSProperties}>
          <p className="big">
            {count ? `${count} common ${count === 1 ? "zero" : "zeros"}, an ${single(count) ? "even" : "odd"} number` : "No common zero"}
          </p>
          <p>
            {!count
              ? "Your functions have no common zero, and no complex one either. Then 1 is a combination of them. The ideal is the whole ring."
              : single(count)
                ? `So one function generates the ideal. In this ring it is a product of ${count / 2} irreducible ${count === 2 ? "element, so it is irreducible itself" : "ones"}.`
                : "So no single function generates the ideal. Admit half the angle."}
          </p>
          {k > 0 && count > 0 && <p>Each of your {on.length === 1 ? "points" : `${on.length} points`} has {2 ** k} points above it. After one halving the number is even, whatever you choose.</p>}
          {k > 0 && <p className="lab">To choose other zeros go back to t.</p>}
        </div>
      </div>
    </>
  );
}
