"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { Choose } from "../kit";
import { dec } from "../numbers";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

import { factors, len, round, type P } from "./plane";
import { fitting, seen } from "./seen";

const PLAIN = 34;
/** The corners stay in this frame, also when the drawing is smaller. */
const FRAME: P = [6, 5.25];
/** The polygon and all that the rounds make of it. */
const rounds = (ps: P[], done: number[]) => done.reduce<P[][]>((l, k) => [...l, round(l[l.length - 1], k)], [ps]);
const FIRST: [string, P[]][] = [
  ["four corners", [[-3, -2], [1, -2], [3, 2], [-3, 0]]],
  ["five corners", [[-3, -2], [2, -3], [3, 1], [0, 1.5], [-2, 3]]],
];

/** Rounds of isosceles triangles on the sides of a polygon. */
export default function OwnRounds() {
  const [n, choose] = useState(0);
  const [ps, put] = useState<P[]>(FIRST[0][1]);
  const [done, add] = useState<number[]>([]);
  const [scale, fit] = useState(PLAIN);
  const v = seen(scale, [0, 0]);
  const all = rounds(ps, done);
  const outside = fitting(all.flat(), PLAIN) < scale;
  const go = (l: number[]) => { add(l); fit(fitting(rounds(ps, l).flat(), PLAIN)); };
  const now = all[all.length - 1];
  const N = ps.length;
  const c = factors(now).map(len);
  const left = c.map((x, l) => (l && x > 1e-9 ? l : 0)).filter(Boolean);
  const says =
    left.length === 0
      ? "Only one point is left, the mean of the corners."
      : left.length > 1
        ? `Besides the mean the parts ${left.join(", ")} are left.`
        : left[0] === 1 || left[0] === N - 1
          ? `Besides the mean only the part ${left[0]} is left. The polygon is regular and runs ${left[0] === 1 ? "against" : "with"} the clock.`
          : `Besides the mean only the part ${left[0]} is left. ${N === 4 ? "It goes forwards and backwards between two points." : "It is a regular star with five points."}`;
  const label = (k: number) => (2 * k === N ? "middles" : `${(360 * k) / N}°`);
  return (
    <>
      <Choose names={FIRST.map((x) => x[0])} at={n} on={(i) => { choose(i); put(FIRST[i][1]); add([]); fit(PLAIN); }} label="The polygon" />
      <div className="duo duo--even">
        <Field v={v} points={ps} names="01234" step={0.25} reach={FRAME} move={(i, p) => put(ps.map((x, j) => (j === i ? p : x)))} says="A polygon whose corners can be moved, and the polygons that arise from it in rounds">
          <path className="body" d={v.d(ps)} />
          {all.slice(1).map((z, i) => <path key={i} className={i === all.length - 2 ? "against" : "hair"} d={v.d(z)} />)}
          {all.length > 1 && all[all.length - 2].map((p, i, z) => <path key={i} className="hair hair--dash" d={v.d([p, now[i], z[(i + 1) % N]], false)} />)}
          {all.length > 1 && now.map((p, i) => <circle key={i} className="spot" cx={v.x(p)} cy={v.y(p)} r={3.5} />)}
        </Field>
        <div className="duo__say">
          <p>Do a round. The angle is the one by which one turns about each tip, against the clock.</p>
          <div className="keys">
            {Array.from({ length: N - 1 }, (_, i) => i + 1).map((k) => <button key={k} type="button" className="drill__link" disabled={done.length > 5} onClick={() => go([...done, k])}>{label(k)}</button>)}
            <button type="button" className="drill__link" disabled={!done.length} onClick={() => go([])}>Begin again</button>
            {outside && <button type="button" className="drill__link" onClick={() => fit(fitting(all.flat(), PLAIN))}>Show everything</button>}
          </div>
          <div aria-live="polite">
            <p>{done.length ? `Rounds so far: ${done.map(label).join(", ")}.` : "No round yet."} {says}</p>
          </div>
        </div>
      </div>
    </>
  );
}
