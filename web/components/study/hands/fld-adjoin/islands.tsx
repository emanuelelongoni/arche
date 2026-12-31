"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { EXAMPLES, exchange, islands } from "./numberings";
import "./adjoin.css";

const names = EXAMPLES.map(({ name: [x, e, rest] }) => (
  <span key={rest} className="adj__poly">
    {x}
    <sup>{e}</sup>
    {rest}
  </span>
));
const first = (n: number) => Array.from({ length: n }, (_, i) => i);
const words = ["no", "one", "two", "three", "four", "five", "six"];

/** The reader numbers the roots of a polynomial, and sees which numberings satisfy the same rational equations. */
export default function Islands() {
  const [k, setK] = useState(1);
  const [at, setAt] = useState(first(3));
  const [held, hold] = useState<number | null>(null);
  const { places, group, law } = EXAMPLES[k];
  const n = places.length;
  const all = islands(group, n);
  const here = all.findIndex((is) => is.some((p) => p.join() === at.join()));
  const size = all[0].length;
  const press = (r: number) => {
    if (held === null) return hold(r);
    if (held !== r) setAt(exchange(at, held, r));
    hold(null);
  };
  const far = Math.max(...places.map(([x, y]) => Math.hypot(x, y)));
  const [W, H, u] = [360, 260, 94 / far];
  const xy = ([x, y]: [number, number]): [number, number] => [Math.round((W / 2 + u * x) * 10) / 10, Math.round((H / 2 - u * y) * 10) / 10];
  return (
    <>
      <Choose
        names={names}
        at={k}
        on={(i) => {
          setK(i);
          setAt(first(EXAMPLES[i].places.length));
          hold(null);
        }}
        label="A polynomial"
      />
      <p>Press two roots one after the other to exchange their numbers.</p>
      <div className="duo">
        <svg viewBox={`0 0 ${W} ${H}`} className="art" role="group" aria-label="The roots in the plane of complex numbers">
          <path d={`M20 ${H / 2}H${W - 20}`} className="axis" />
          {places.map((p, r) => {
            const [x, y] = xy(p);
            const no = at.indexOf(r) + 1;
            return (
              <g key={r} className="adj__root" role="button" tabIndex={0} aria-pressed={held === r} aria-label={`The root with the number ${no}`} onClick={() => press(r)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), press(r))}>
                <circle cx={x} cy={y} r={24} className="hit" />
                <circle cx={x} cy={y} r={16} className={held === r ? "adj__disc adj__disc--held" : "adj__disc"} />
                <text x={x} y={y + 6} className="adj__no adj__no--0">
                  {no}
                </text>
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">
            {all.length === 1 ? `One island. All roots cost ${size}.` : `${all.length} islands of ${size}. All roots cost ${size}.`}
          </p>
          <div className="adj__sea" role="img" aria-label={`Your numbering lies on island ${here + 1} of ${all.length}`}>
            {all.map((is, i) => (
              <span key={i} className={i === here ? "adj__isle adj__isle--here" : "adj__isle"}>
                {is.map((p) => (
                  <i key={p.join()} className={p.join() === at.join() ? "adj__me" : ""} />
                ))}
              </span>
            ))}
          </div>
          <p>
            {all.length === 1
              ? `Whatever numbers you give, the same rational equations are true. All ${size} automorphisms are there.`
              : here === 0
                ? `Your numbering is the large dot. On its island ${law} is true, and on no other.`
                : `On your island it is false that ${law}. ${size === 1 ? "Every automorphism over ℚ fixes each rational root, so your numbering is alone." : `Counting yours, ${words[size] ?? size} numberings satisfy the same rational equations.`}`}
          </p>
        </div>
      </div>
    </>
  );
}
