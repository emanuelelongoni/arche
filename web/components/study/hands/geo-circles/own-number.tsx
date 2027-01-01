"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { Sheet } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import "../geo-triangle/triangle.css";
import { centre, circle, far, len, radius, straight, sub, trace, turnIn, type P, type V } from "./round";

const v = seen(26);
const PAIRS: [string, V, V][] = [
  ["a coin in a ring", circle([0, 0], 5), circle([1.5, 0], 1.5)],
  ["two that cross", circle([-1.5, 0], 3), circle([2, 0], 2)],
  ["two that are apart", circle([-3, 0], 2), circle([2.5, 0], 1.5)],
];
const number = (a: V, b: V) => (radius(a) ** 2 + radius(b) ** 2 - far(centre(a), centre(b)) ** 2) / (2 * radius(a) * radius(b));
/** Rounded in the same way on both sides of 0, so that g and −g look alike. */
const round = (g: number) => dec(Math.sign(g) * (Math.abs(g) + 1e-9), 4);

/** Two circles, their images under an inversion, and the number that stays. */
export default function OwnNumber() {
  const [i, choose] = useState(0);
  const [c, put] = useState<P>([6, 2]);
  const [, a, b] = PAIRS[i];
  const n = circle(c, 4);
  const [A, B] = [turnIn(n, a), turnIn(n, b)];
  const flat = [a, b].some((k) => Math.abs(far(c, centre(k)) - radius(k)) < 0.02) || straight(A) || straight(B);
  let w = v;
  if (!flat) {
    const [p, q, s, t] = [centre(A), centre(B), radius(A), radius(B)];
    const lo = [0, 1].map((j) => Math.min(p[j] - s, q[j] - t));
    const hi = [0, 1].map((j) => Math.max(p[j] + s, q[j] + t));
    w = seen(Math.min(400 / (hi[0] - lo[0]), 360 / (hi[1] - lo[1])), [(lo[0] + hi[0]) / 2, (lo[1] + hi[1]) / 2]);
  }
  const say = (x: V, y: V) => `radii ${dec(radius(x), 2)} and ${dec(radius(y), 2)}, centres ${dec(len(sub(centre(x), centre(y))), 2)} apart`;
  return (
    <>
      <Choose names={PAIRS.map((x) => x[0])} at={i} on={choose} label="The two circles" />
      <div className="duo duo--even">
        <Field v={v} points={[c]} names="o" step={0.5} move={(_, q) => put(q)} says="Two circles and the centre of an inversion that can be moved">
          <path className="with" d={trace(v, a)} />
          <path className="against" d={trace(v, b)} />
        </Field>
        <Sheet says={flat ? "One of the images is a line" : "The images of the two circles, drawn as large as possible"}>
          {!flat && <><path className="with" d={trace(w, A)} /><path className="against" d={trace(w, B)} /></>}
        </Sheet>
      </div>
      <div className="duo__say" aria-live="polite">
        <p>Before: {say(a, b)}. The number is about {round(number(a, b))}.</p>
        {flat ? <p>The centre o lies on one of the circles, or almost. On the circle, the image of this circle is a line and has no radius, and the formula says nothing.</p> : <p>After the inversion with the centre o, with rounded lengths: {say(A, B)}. The number is about {round(number(A, B))}.</p>}
      </div>
    </>
  );
}
