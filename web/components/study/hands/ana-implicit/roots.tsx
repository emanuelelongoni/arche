"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, graph, round } from "../ana-shared/plot";
import { roots } from "./lands";

const CASES = [
  { name: "roots 1 and 3", b: -4, c: 3 },
  { name: "roots 1.8 and 2.2", b: -4, c: 3.96 },
  { name: "twice the root 2", b: -4, c: 4 },
];
const X = (t: number) => 480 + 190 * (t - 2);
const Y = (v: number) => 170 - 70 * v;
const show = (v: number) => v.toFixed(4).replace("-", "−");

/** The same small change of the constant term, for a simple root and for a double one. */
export default function Roots() {
  const [k, setK] = useState(0);
  const [e, setE] = useState(0);
  const p = CASES[k];
  const change = e / 1000;
  const now = roots(p.b, p.c + change);
  const before = roots(p.b, p.c);
  const move = now.length ? Math.max(...now.map((r, i) => Math.abs(r - (before[i] ?? before[0])))) : 0;
  return (
    <>
      <Choose names={CASES.map((c) => c.name)} at={k} on={setK} label="The polynomial" />
      <p>
        Change the constant term of t² − 4t + {p.c} by <Scrub value={e} min={-50} max={50} px={8} label="The change of the constant term in thousandths" on={setE} /> thousandths.
      </p>
      <svg viewBox="0 0 960 300" className="art" role="img" aria-label={`The polynomial with ${now.length} real ${now.length === 1 ? "root" : "roots"}`}>
        <path className="axis" d={`M40 ${Y(0)}H920`} />
        <path className="rl-thin" d={graph((t) => t * t + p.b * t + p.c, X, Y, 0.35, 3.65)} />
        <path className="rl-a" d={graph((t) => t * t + p.b * t + p.c + change, X, Y, 0.35, 3.65)} />
        {before.map((r) => (
          <circle key={r} className="rl-open" cx={round(X(r))} cy={Y(0)} r={7} />
        ))}
        {now.map((r) => (
          <circle key={r} className="rl-dot--b" cx={round(X(r))} cy={Y(0)} r={6} />
        ))}
      </svg>
      <Said tall="6em">
        <p className="big">{now.length === 0 ? "There is no real root any more." : now.length === 1 ? `One double root, ${show(now[0])}.` : `The roots are ${show(now[0])} and ${show(now[1])}.`}</p>
        <p>
          {e === 0
            ? "Nothing has been changed yet."
            : now.length === 0
              ? "The parabola has been lifted off the axis."
              : `Each root has moved by ${move.toFixed(4)}. That is ${(move / Math.abs(change)).toFixed(1)} times the change of the coefficient.`}
        </p>
      </Said>
      <p className="lab">Rings are the roots before the change. For the double root, make the change four times as small and see what becomes of the move.</p>
    </>
  );
}
