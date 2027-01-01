"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { Dial } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import "../geo-triangle/triangle.css";
import { by, circle, dot, len, line, prod, trace, type P, type V } from "./round";

const v = seen(34);
const num = (x: number) => dec(Math.abs(x) < 5e-4 ? 0 : x, 2);
const say = (k: V) => `(${num(k[0])}, ${num(k[1])}${k[2] < -5e-4 ? " − " : " + "}${num(Math.abs(k[2]))}i, ${num(k[3])})`;

/** Two figures, their vectors and the product. */
export default function OwnVectors() {
  const [kind, choose] = useState(1);
  const [[a, b], put] = useState<P[]>([[-1, 0], [2, 0]]);
  const [s, size] = useState(5);
  const first = circle(a, s);
  const u: P = len(b) > 0.01 ? by(1 / len(b), b) : [1, 0];
  const second = kind ? line(u, dot(u, b)) : circle(b, 2);
  const g = prod(first, second);
  const h = Math.abs(dot(u, a) - dot(u, b));
  const size1 = Math.abs(g);
  const one = [1, -1].some((t) => first.every((x, j) => Math.abs(x - t * second[j]) < 1e-6));
  return (
    <>
      <Choose names={["two circles", "a circle and a line"]} at={kind} on={choose} label="The figures" />
      <Dial id="vectors-size" label={<>Radius of the first circle {dec(s, 2)}</>} value={s} min={0.5} max={5} step={0.25} on={size} says={dec(s, 2)} />
      <div className="duo duo--even">
        <Field v={v} points={[a, b]} names="ab" kinds={["a", "b"]} step={0.5} move={(i, p) => put(i ? [a, p] : [p, b])} says="Two figures that can be moved">
          <path className="hair" d={v.d([[-7, 0], [7, 0]], false)} />
          <path className="hair" d={v.d([[0, -6], [0, 6]], false)} />
          <path className="with" d={trace(v, first)} />
          <path className="against" d={trace(v, second)} />
        </Field>
        <div className="duo__say" aria-live="polite">
          <p>The first circle is the vector {say(first)}.</p>
          <p>{kind ? "The line" : "The second circle, of radius 2,"} is the vector {say(second)}.</p>
          <p>Their product is {dec(g, 3)}. {kind ? `The line is at the distance ${dec(h, 2)} from a, and ${dec(h, 2)} : ${dec(s, 2)} = ${dec(h / s, 3)}.` : ""}</p>
          <p>{one ? "Both are the same circle." : Math.abs(size1 - 1) < 1e-6 ? "They touch." : size1 < 1 ? `They cross at the angle ${dec((Math.acos(size1) * 180) / Math.PI, 1)}°.` : "They have no common point."}</p>
        </div>
      </div>
    </>
  );
}
