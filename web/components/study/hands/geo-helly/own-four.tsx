"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Frac } from "../kit";
import { gcd } from "../numbers";
import { Field, LETTERS, view } from "./field";
import { relation, type P } from "./small";
import "./helly.css";

const GIVEN: { name: string; p: P[] }[] = [
  { name: "a crossing", p: [[-4, -3], [4, -2], [3, 3], [-3, 4]] },
  { name: "one inside", p: [[-4, -3], [4, -3], [0, 4], [0, -1]] },
  { name: "on one line", p: [[-4, -2], [-2, -1], [2, 1], [4, 2]] },
];
const v = view(42);
const list = (i: number[]) => i.map((k) => LETTERS[k]).join(", ").replace(/, (?=[a-z]$)/, " and ");

/** Four points that the reader moves, and the two groups into which they fall. */
export default function OwnFour() {
  const [p, set] = useState(GIVEN[0].p);
  const raw = relation(p);
  const g = raw.reduce(gcd, 0);
  const c = raw.map((x) => x / g);
  const plus = [0, 1, 2, 3].filter((i) => c[i] > 0);
  const minus = [0, 1, 2, 3].filter((i) => c[i] < 0);
  const free = [0, 1, 2, 3].filter((i) => c[i] === 0);
  const s = plus.reduce((a, i) => a + c[i], 0);
  const z: P = [0, 1].map((k) => plus.reduce((a, i) => a + c[i] * p[i][k], 0) / s) as unknown as P;
  const mean = (group: number[]) =>
    group.map((i, k) => (
      <span key={i}>
        {k > 0 && " + "}
        {Math.abs(c[i]) !== s && <Frac n={Math.abs(c[i])} d={s} />}
        <i>{LETTERS[i]}</i>
      </span>
    ));
  return (
    <>
      <p>Pull the four points. They always fall into two groups whose hulls have a common point.</p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => String(x.p) === String(p))} on={(i) => set(GIVEN[i].p)} label="Four points to begin with" />
      <div className="duo duo--even">
        <Field v={v} points={p} move={(i, q) => set(p.map((x, k) => (k === i ? q : x)))} kinds={c.map((x) => (x > 0 ? "a" : "b"))} says={`The groups are ${list(plus)}, and ${list(minus)}`} over={<circle className="spot" cx={v.x(z)} cy={v.y(z)} r={6} />}>
          {[plus, minus].map((q, k) => (
            <path key={k} className={q.length > 2 ? "body" : ""} d={v.d(q.map((i) => p[i]))} />
          ))}
          {[plus, minus].map((q, k) => (
            <path key={k} className={`hop hop-${k ? "b" : "a"}`} strokeWidth={2.4} d={v.d(q.map((i) => p[i]))} />
          ))}
        </Field>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as CSSProperties}>
          <p className="big">
            {list(plus)} on one side, {list(minus)} on the other.
          </p>
          <p>
            The hollow point is {mean(plus)}, and it is also {mean(minus)}.
          </p>
          {free.length > 0 && <p>{list(free)} {free.length > 1 ? "are" : "is"} not needed, and may join either group.</p>}
        </div>
      </div>
    </>
  );
}
