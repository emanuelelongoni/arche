"use client";

import { useState } from "react";
import { FIELDS, SYMMETRIES, bunches, fieldOf, move, no, orbit, point, same, type Num } from "./between";
import { Diagram } from "./diagram";
import "./between.css";

const TERMS = [["c", 1, 0], ["ic", 1, 1], ["c²", 2, 0], ["ic²", 2, 1], ["c³", 3, 0], ["ic³", 3, 1], ["i", 0, 1]] as const;
export const NAMES = ["the identity", "the quarter turn", "the half turn", "the three-quarter turn", "the reflection that fixes c", "the reflection that exchanges c and ic", "the reflection that fixes ic", "the reflection that exchanges c and −ic"];

/** The reader puts a number together and sees which symmetries fix it, and so which field it generates. */
export default function Ten() {
  const [on, setOn] = useState([0, 1]);
  const z: Num = [[0, 0], [0, 0], [0, 0], [0, 0]];
  for (const k of on) z[TERMS[k][1]][TERMS[k][2]] = 1;
  const fix = SYMMETRIES.filter((s) => same(move(s, z), z)).map(no);
  const f = fieldOf(fix);
  const images = orbit(z).map(point);
  const far = Math.max(1.2, ...images.map(([x, y]) => Math.hypot(x, y)));
  const places = images.map(([x, y]) => [100 + (76 * x) / far, 100 - (76 * y) / far]);
  // marks that overlap get their number, a little further out than their middle
  const close = bunches(places, 11).filter((b) => b.length > 1).map((b) => {
    const [x, y] = [0, 1].map((i) => b.reduce((s, p) => s + p[i], 0) / b.length);
    const r = Math.hypot(x - 100, y - 100);
    const [u, v] = r > 1 ? [(x - 100) / r, (y - 100) / r] : [0.7, -0.7];
    const out = 14 + Math.max(...b.map((p) => (p[0] - x) * u + (p[1] - y) * v));
    return { n: b.length, x: x + out * u, y: y + out * v + 4.5 };
  });
  const degree = 8 / fix.length;
  return (
    <>
      <p>Put a number together from these terms, where <i>c</i> is the fourth root of 2.</p>
      <div className="choose" role="group" aria-label="The terms of the number">
        {TERMS.map(([name], k) => (
          <button key={k} type="button" aria-pressed={on.includes(k)} onClick={() => setOn(on.includes(k) ? on.filter((t) => t !== k) : [...on, k].sort((a, b) => a - b))}>
            <i>{name}</i>
          </button>
        ))}
      </div>
      <div className="duo">
        <Diagram on={[f]} says={`The diagram of the ten fields. The number generates ${f === 0 ? "the whole field" : f === 9 ? "only the rational numbers" : `the field of ${FIELDS[f].name}`}`} />
        <svg viewBox="0 0 200 200" className="art btw__small" role="img" aria-label={`The number has ${degree} different image${degree === 1 ? "" : "s"}${close.length ? `, and some of them lie close together: ${close.map((b) => b.n).join(", ")}` : ""}`}>
          <path d="M100 8V192M8 100H192" className="btw__axis" />
          {places.map(([x, y], k) => <circle key={k} cx={x.toFixed(1)} cy={y.toFixed(1)} r={k ? 5 : 7} className={k ? "btw__open" : "btw__root"} />).reverse()}
          {close.map((b, k) => <text key={k} x={b.x.toFixed(1)} y={b.y.toFixed(1)} className="btw__no">{b.n}</text>)}
        </svg>
      </div>
      <div aria-live="polite">
        <p className="big">
          {on.length ? on.map((k) => TERMS[k][0]).join(" + ") : "0"} has {degree} {degree === 1 ? "image" : "different images"}, so its degree is {degree}.
        </p>
        {close.length > 0 && <p>A small number in the picture says how many different images lie there close together.</p>}
        <p>
          {fix.length === 1 ? "Only the identity fixes it, and it generates the whole field." : fix.length === 8 ? "All eight symmetries fix it. It is a rational number." : `It is fixed by ${fix.map((k) => NAMES[k]).join(", ")}.`}
        </p>
      </div>
    </>
  );
}
