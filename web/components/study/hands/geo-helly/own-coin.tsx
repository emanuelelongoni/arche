"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { Field, LETTERS, view } from "./field";
import { down, smallest, up, type P } from "./small";
import "./helly.css";

const GIVEN: { name: string; p: P[] }[] = [
  { name: "held by three", p: [[-3, -2], [3, -2], [0, 3], [1, 0], [-1, 1]] },
  { name: "held by two", p: [[-4, 0], [4, 0], [0, 1], [2, -2], [-1, 2]] },
  { name: "a heap and one", p: [[-3, 0], [-3, 0], [-3, 0], [-3, 0], [3, 0]] },
];
const v = view(36);

/** Five crumbs that the reader moves, the smallest coin on them, and who holds it. */
export default function OwnCoin() {
  const [p, set] = useState(GIVEN[0].p);
  const { c, r, by, t } = smallest(p);
  const mean: P = [0, 1].map((k) => p.reduce((a, q) => a + q[k], 0) / p.length) as unknown as P;
  const d = Math.max(...p.flatMap((a) => p.map((b) => Math.hypot(a[0] - b[0], a[1] - b[1]))));
  return (
    <>
      <p>Pull the five crumbs. The disc is the smallest one that covers them, and its centre is hollow. The small amber point is the mean.</p>
      <Choose names={GIVEN.map((x) => x.name)} at={GIVEN.findIndex((x) => String(x.p) === String(p))} on={(i) => set(GIVEN[i].p)} label="Five crumbs to begin with" />
      <div className="duo duo--even">
        <Field
          v={v}
          points={p}
          move={(i, q) => set(p.map((x, k) => (k === i ? q : x)))}
          kinds={p.map((_, i) => (by.includes(i) ? "a" : "b"))}
          says={`The smallest disc has the radius ${dec(r)} and is held by ${by.map((i) => LETTERS[i]).join(", ")}`}
          over={
            <>
              <circle className="dot-b" cx={v.x(mean)} cy={v.y(mean)} r={4.5} />
              <circle className="spot" cx={v.x(c)} cy={v.y(c)} r={6} />
            </>
          }
        >
          <circle className="body" cx={v.x(c)} cy={v.y(c)} r={r * v.s} />
          <circle className="rim" cx={v.x(c)} cy={v.y(c)} r={r * v.s} />
          <path className="rim rim--far" d={v.d(by.map((i) => p[i]))} />
        </Field>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
          <p className="big">{by.length === 1 ? "All crumbs lie on one heap." : `Held by ${by.map((i) => LETTERS[i]).join(by.length > 2 ? ", " : " and ")}. The radius is ${dec(r)}.`}</p>
          {by.length > 1 && (
            <>
              <p>
                The centre is{" "}
                {by.map((i, k) => (
                  <span key={i}>
                    {k > 0 && " + "}
                    {dec(t[k])} <i>{LETTERS[i]}</i>
                  </span>
                ))}
                .
              </p>
              <p>
                No two crumbs are more than {dec(up(d))} apart. So the radius is at most {dec(up(d / Math.sqrt(3)))}, and at least {dec(down(d / 2))}.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
