"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { Choose } from "../kit";
import { clamp, dec } from "../numbers";
import { add, area, by, len, mul, parts, sides, V, W, type P, type T } from "./plane";
import { seen } from "./seen";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

const PLAIN = 44;
const s3 = Math.sqrt(3);
/** The corners stay in this frame, also when the drawing is smaller. */
const FRAME: P = [4.5, 4];
/** Without the noise of the last digits, so that equal numbers are shown with equal digits. */
const clean = (x: number) => Number(x.toFixed(9));
/** The tips of the equilateral triangles on the right of the three sides. */
const tips = (ps: P[]) => ps.map((p, i) => add(p, mul([0.5, -s3 / 2], add(ps[(i + 1) % 3], by(-1, p)))));
/** The largest scale, at most the plain one, in which the corners and the tips are in the picture. The centres lie between them. */
const fitting = (ps: P[]) => {
  const all = [...ps, ...tips(ps)];
  const [x, y] = [0, 1].map((k) => Math.max(1, ...all.map((p) => Math.abs(p[k]))));
  return Math.min(PLAIN, Math.floor(Math.min(204 / x, 184 / y)));
};
const FIRST: [string, P[]][] = [["crooked", [[-1, 3], [-3, 0], [4, -3]]], ["the other way round", [[-1, 3], [4, -3], [-3, 0]]], ["flat", [[-3, -1.5], [0, 0], [3, 1.5]]], ["equilateral", [[0, 3], [-1.5 * s3, -1.5], [1.5 * s3, -1.5]]]];

/** The reader's triangle as the sum of two equilateral ones around its centroid. */
export default function OwnParts() {
  const [k, choose] = useState(0);
  const [ps, put] = useState<P[]>(FIRST[0][1]);
  const [last, see] = useState(0);
  const [scale, fit] = useState(PLAIN);
  const v = seen(scale, [0, 0]);
  const t = ps as unknown as T;
  const { g, Q, P: R } = parts(t);
  const one = [Q, mul(W, Q), mul(V, Q)].map((p) => add(g, p));
  const two = [R, mul(V, R), mul(W, R)].map((p) => add(g, p));
  const [q, r, F] = [len(Q), len(R), area(t)];
  const sum = sides(t).reduce((s, x) => s + x * x, 0);
  const none = sum < 1e-9;
  const outside = last === 2 && fitting(ps) < scale;
  const outer = [Q, mul(W, Q), mul(V, Q)].map((p) => add(g, by(-1, p)));
  const pure = Math.min(q, r) < 0.06 * Math.max(q, r);
  const exact = Math.min(q, r) < 1e-9;
  const says = none
    ? "All three corners are one point, and both parts are gone."
    : exact
      ? "One part is a point. Your triangle is equilateral."
    : pure
      ? "One part has shrunk almost to a point. Your triangle is almost equilateral."
      : Math.abs(F) < 1e-9
        ? "Both parts are equally large. The three points are on one line."
        : F > 0
          ? "The part that runs against the clock is the larger one, and so a, b, c run against the clock."
          : "The part that runs with the clock is the larger one, and so a, b, c run with the clock.";
  const letters = (tri: P[], cls: string) => tri.map((p, i) => <text key={cls + i} className="mark" style={{ fontSize: 14 }} x={v.x(p) + 5} y={v.y(p) + 15}>{"abc"[i]}</text>);
  return (
    <>
      <Choose names={FIRST.map((x) => x[0])} at={k} on={(i) => { choose(i); put(FIRST[i][1]); if (last === 2) fit(fitting(FIRST[i][1])); }} label="A triangle to begin with" />
      <div className="duo duo--even">
        <Field v={v} points={ps} names="abc" step={0.25} move={(i, p) => { choose(-1); const q: P = [clamp(p[0], -FRAME[0], FRAME[0]), clamp(p[1], -FRAME[1], FRAME[1])]; put(ps.map((x, j) => (j === i ? q : x))); }} says="A triangle whose corners can be moved, with its two equilateral parts">
          <path className="body" d={v.d(ps)} />
          {last === 0 && !none && (
            <>
              <path className="with" d={v.d(one)} />
              <path className="against" d={v.d(two)} />
              {letters(one, "q")}
              {letters(two, "p")}
            </>
          )}
          {last === 1 && ps.map((p, i) => <path key={i} className="hair" d={v.d([g, one[i], p], false)} />)}
          {last === 1 && one.map((p, i) => <path key={i} className="with" d={v.d([g, p], false)} />)}
          {last === 1 && one.map((p, i) => <path key={i} className="against" d={v.d([p, ps[i]], false)} />)}
          {last === 2 && !none && (
            <>
              {tips(ps).map((tip, i) => <path key={i} className="hair" d={v.d([ps[i], tip, ps[(i + 1) % 3]], false)} />)}
              <path className="with" d={v.d(outer)} />
            </>
          )}
          <circle className="spot" cx={v.x(g)} cy={v.y(g)} r={4} />
        </Field>
        <div className="duo__say" aria-live="polite">
          <Choose names={["the parts", "the arrows", "triangles on the sides"]} at={last} on={(i) => { see(i); fit(i === 2 ? fitting(ps) : PLAIN); }} label="What to show" />
          {outside && (
            <p>
              A tip is outside the picture.{" "}
              <button type="button" className="drill__link" onClick={() => fit(fitting(ps))}>
                Show everything
              </button>
            </p>
          )}
          <p>{last === 2 && !none ? `Go around from a to b, to c and back to a. On the right of each side stands an equilateral triangle. (If the two ends of a side are the same point, its triangle is only this point.) ${Math.abs(F) < 1e-9 ? "The three points are on one line, so nothing is inside or outside." : F > 0 ? "Here this is outside." : "The corners run with the clock, so this is the side on which the third corner lies."} The centres form the first part, turned by half a turn.` : says}</p>
          <p>The sizes are {dec(q, 2)} (against the clock) and {dec(r, 2)} (with the clock).</p>
          <p>The sum of their squares, times 9, is {dec(clean(9 * (q * q + r * r)), 2)}. The squares of the sides add up to {dec(clean(sum), 2)}.</p>
          <p>The area, with its sign, is {dec(F, 2)}.</p>
        </div>
      </div>
    </>
  );
}
