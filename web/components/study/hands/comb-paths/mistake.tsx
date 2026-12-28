"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { Tap, count } from "../grp-permutations/draw";
import { ahead, catalan, reflected, sign } from "./cuts";
import "./paths.css";

const read = (s: string) => [...s].map((x) => (x === "(" ? 1 : -1) as number);
const GIVEN = ["())(()()", "(()())()", ")(()())(", "()()()()"].map(read);
const X = (i: number) => 26 + 43.5 * i;

/** Eight brackets as a path, its first mistake, and what comes out if the beginning is reflected. */
export default function Mistake() {
  const [b, set] = useState(GIVEN[0]);
  const heights = b.reduce((h, x) => [...h, h.at(-1)! + x], [0]);
  const end = heights.at(-1)!;
  // A sequence with equally many of both is reflected at the height −1, its image, which ends at 2, at the height 1.
  const t = end === 0 ? ahead(b, -1) : end === 2 ? ahead(b, 1) : 0;
  const c = reflected(b, t);
  const other = c.reduce((h, x) => [...h, h.at(-1)! + x], [0]);
  const n = b.length / 2;
  const [open, all] = [(b.length + end) / 2, 70];
  const tall = Math.min(20, 78 / Math.max(...heights.map(Math.abs)));
  const Y = (h: number) => 86 - tall * h;
  const way = (h: number[]) => `M${h.map((y, i) => `${X(i)} ${Y(y)}`).join("L")}`;
  return (
    <>
      <p>Press a bracket to turn it round.</p>
      <Choose names={GIVEN.map((g, i) => <span key={i} className="mist__signs">{sign(g)}</span>)} at={GIVEN.findIndex((g) => g.join() === b.join())} on={(i) => set(GIVEN[i])} label="A sequence to begin with" />
      <svg viewBox="0 0 400 230" className="art art--square rings mist" style={{ maxWidth: 620, marginInline: "auto" }} role="group" aria-label={`The sequence ${sign(b)} as a path`}>
        <path className="mist__zero" d={`M${X(0)} ${Y(0)}H${X(8)}`} />
        {t > 0 && <path className="mist__minus" d={`M${X(0)} ${Y(end ? 1 : -1)}H${X(8)}`} />}
        {t > 0 && <path className="mist__way mist__way--back" d={way(other.slice(0, t + 1))} transform={`translate(0 ${2 * tall * (end ? -1 : 1)})`} />}
        <path className="mist__way" d={way(heights)} />
        {t > 0 && <circle cx={X(t)} cy={Y(heights[t])} r={6} className="mist__first" />}
        {b.map((x, i) => (
          <Tap key={i} x={X(i + 0.5)} y={202} r={21} label={`${i + 1}: ${x > 0 ? "opening" : "closing"}`} on={() => set(b.map((y, j) => (j === i ? -y : y)))}>
            <circle r={18} className={`spot ${i < t ? "spot--other" : ""}`} />
            <text y={8}>{x > 0 ? "(" : ")"}</text>
          </Tap>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">
          {end === 0 ? (t ? `The first mistake comes at the ${place(t)} bracket.` : "Balanced: there is no first mistake.") : `${count(open, "opening bracket")} and ${b.length - open} closing.`}
        </p>
        <p>
          {end === 0
            ? t
              ? `Exchange the kinds up to there, and you get `
              : `So there is nothing to exchange. This is one of the ${catalan(n)} good ones among the ${all} sequences with ${n} brackets of each kind.`
            : end === 2
              ? `Up to the ${place(t)} bracket there is, for the first time, one opening bracket too many. Exchange the kinds up to there, and you get `
              : `The proof speaks of ${n} brackets of each kind, and of ${n + 1} opening and ${n - 1} closing ones.`}
          {t > 0 && (
            <>
              <span className="mist__signs">{sign(c)}</span>, with {end ? `${n} of each kind, and not balanced` : `${n + 1} opening and ${n - 1} closing brackets`}.
            </>
          )}
        </p>
        {t > 0 && (
          <p className="hands__acts">
            <button type="button" className="btn btn--primary" onClick={() => set(c)}>Exchange the beginning</button>
          </p>
        )}
      </div>
    </>
  );
}
const place = (t: number) => ["", "first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth"][t];
