"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { path, SHAPES } from "./figures";
import "./size.css";

const R = 128;
const names = SHAPES.map((s) => s.name);

/** Two figures and the cut that the theorem makes. Painting the figures inside one another in turn gives the two parts. */
export default function OwnFigures() {
  const [m, setM] = useState(1);
  const [n, setN] = useState(3);
  const alike = m === n;
  // The drawing stops with a light layer on both sides, because the centre is light: it lies in every layer, and the rule sends it back.
  // f shrinks the left figure into the right one, and g the right one into the left one.
  const f = alike ? 1 : SHAPES[n].r;
  const g = alike ? 1 : SHAPES[m].r;
  const nest = (first: number, one: number, two: number, x: number, dark: boolean) => {
    const all = [];
    let k = 1;
    for (let i = 0; i < 60 && k > 0.006; i++) {
      const even = i % 2 === 0;
      all.push(<path key={i} className={even === dark ? "keep" : "move"} d={path(even ? first : first === m ? n : m, k, R, x, 142)} />);
      k *= even ? one : two;
    }
    const lastIsDark = (all.length % 2 === 1) === dark;
    return lastIsDark ? all.slice(0, -1) : all;
  };
  return (
    <>
      <div className="hands__acts">
        <Choose label="The left figure" names={names} at={m} on={setM} />
        <Choose label="The right figure" names={names} at={n} on={setN} />
      </div>
      <svg viewBox="0 0 640 284" className="art art--square cutfig" role="img" aria-label={`A ${names[m]} and a ${names[n]}, each cut into a dark and a light part`}>
        {alike ? <path className="move" d={path(m, 1, R, 164, 142)} /> : nest(m, g, f, 164, true)}
        {alike ? <path className="move" d={path(n, 1, R, 476, 142)} /> : nest(n, f, g, 476, false)}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">{alike ? "The same figure twice." : `A ${names[m]} and a ${names[n]}, each in two parts.`}</p>
        <p>
          {alike
            ? "Here nothing has to be cut. Every point lies in every layer, so the whole figure is light, and the dark part is empty."
            : `The dark part on the right is the dark part on the left, ${f === 1 ? "not changed at all" : `made ${dec(f)} times as large`}. The light part on the left is the light part on the right, ${g === 1 ? "not changed at all" : `made ${dec(g)} times as large`}. The drawing stops after some layers. In the cut itself they have no end, and both centres are light.`}
        </p>
      </div>
    </>
  );
}
