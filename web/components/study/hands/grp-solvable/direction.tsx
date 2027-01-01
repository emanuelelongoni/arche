"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub } from "../kit";
import { act, hunt, returns, type Square } from "./perm";
import "./solvable.css";

const CASES: { name: string; p: number; m: Square; v: [number, number] }[] = [
  { name: "Modulo 5", p: 5, m: [0, 4, 1, 0], v: [1, 0] },
  { name: "Modulo 7", p: 7, m: [3, 1, 1, 3], v: [1, 0] },
  { name: "Three turns modulo 2", p: 2, m: [0, 1, 1, 1], v: [1, 0] },
];
const pair = (v: readonly number[]) => `(${v.join(", ")})`;

/** Apply α − 1, α − 2, … until nothing is left. The last vector before 0 is a direction that α keeps. */
export default function Direction() {
  const [c, choose] = useState(0);
  const [m, set] = useState<Square>(CASES[0].m);
  const [v, start] = useState<readonly number[]>(CASES[0].v);
  const { p } = CASES[c];
  const steps = hunt(m, v, p);
  const zero = !steps.at(-1)!.some(Boolean);
  const good = returns(m, p);
  const w = steps.at(-2);
  const entry = (i: number) => <Scrub key={i} value={m[i]} min={0} max={p - 1} label={`Entry ${i + 1} of the matrix`} on={(n) => set(m.map((x, j) => (j === i ? n : x)) as unknown as Square)} />;
  return (
    <>
      <Choose names={CASES.map((k) => k.name)} at={c} on={(i) => (choose(i), set(CASES[i].m), start(CASES[i].v))} label="Examples" />
      <p className="big">
        α sends (<i>x</i>, <i>y</i>) to ({entry(0)}<i>x</i> + {entry(1)}<i>y</i>, {entry(2)}<i>x</i> + {entry(3)}<i>y</i>)
      </p>
      <p className="big">
        <i>v</i> = (
        {[0, 1].map((i) => (
          <span key={i}>
            {i ? ", " : ""}
            <Scrub value={v[i]} min={0} max={p - 1} label={i ? "Second number of v" : "First number of v"} on={(n) => start(v.map((x, j) => (j === i ? n : x)))} />
          </span>
        ))}
        )
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as CSSProperties}>
        <p>{good ? `Here α, applied ${p - 1 === 1 ? "once" : `${p - 1} times`}, is the identity.` : `Here α, applied ${p - 1 === 1 ? "once" : `${p - 1} times`}, is not the identity.`}</p>
        <ol className="gs-steps">
          {steps.map((s, i) => (
            <li key={i} data-on={(zero && i === steps.length - 2) || undefined}>
              {i ? `Apply α − ${i}: ` : "Begin with "}
              {pair(s)}
            </li>
          ))}
        </ol>
        <p className="big">
          {!v.some(Boolean)
            ? "Begin with a vector that is not 0."
            : zero && w
              ? `α sends ${pair(w)} to ${pair(act(m, w, p))}, ${steps.length - 1 === 1 ? "itself" : `${steps.length - 1} times itself`}.`
              : "These steps do not lead from this v to 0. No direction is found in this way."}
        </p>
      </div>
    </>
  );
}
