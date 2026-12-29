"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { FIELDS, gcd, name, orbits } from "./gf";
import "./finite.css";

const SIZES = [16, 32, 64];
const [W, R] = [360, 4.6];

/** The reader chooses a number of steps of squaring and sees which elements are back where they began. */
export default function Steps() {
  const [i, setI] = useState(2);
  const [m, setM] = useState(4);
  const f = FIELDS[SIZES[i]];
  const all = [...orbits(f)].sort((a, b) => a.length - b.length);
  const g = gcd(m, f.n);
  const back = 2 ** g;
  const list = all.filter((o) => g % o.length === 0).flat();
  // The rings stand in rows: the small ones first.
  const places: { o: number[]; x: number; y: number; r: number }[] = [];
  let [x, y] = [0, 34];
  for (const o of all) {
    const r = o.length === 1 ? 0 : 5 + 2.7 * o.length;
    const w = 2 * r + 24;
    if (x + w > W) [x, y] = [0, y + 62];
    places.push({ o, x: x + w / 2, y, r });
    x += w;
  }
  return (
    <>
      <Choose names={SIZES.map((s) => `${s} elements`)} at={i} on={setI} label="How many elements the field has" />
      <p>
        Squaring leads from each dot to the next one on its ring. Which elements are back after{" "}
        <Scrub value={m} min={1} max={12} label="The number of steps" on={setM} /> {m === 1 ? "step" : "steps"}?
      </p>
      <div className="duo">
        <svg viewBox={`0 0 ${W} ${y + 36}`} className="art" role="img" aria-label={`${back} of ${SIZES[i]} elements return`}>
          {places.map(({ o, x, y, r }, k) => {
            const on = g % o.length === 0;
            return (
              <g key={k}>
                {o.length > 1 && <circle cx={x} cy={y} r={r} className={on ? "fin__ring fin__ring--on" : "fin__ring"} />}
                {o.map((e, j) => {
                  const t = (2 * Math.PI * j) / o.length - Math.PI / 2;
                  return <circle key={e} cx={(x + r * Math.cos(t)).toFixed(1)} cy={(y + r * Math.sin(t)).toFixed(1)} r={on ? R + 1.4 : R} className={on ? "fin__dot fin__dot--on" : "fin__dot"} />;
                })}
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">
            {back} elements return after {m} {m === 1 ? "step" : "steps"}.
          </p>
          <p>
            So x<sup>{2 ** m}</sup> = x has {back} solutions here{2 ** m > SIZES[i] ? "" : `, and its degree would allow ${2 ** m}`}.
          </p>
          <p>
            {back === SIZES[i]
              ? "After so many steps every ring has gone round a whole number of times."
              : back <= 8
                ? `They are ${list.slice(0, -1).map((e) => name(f, e)).join(", ")} and ${name(f, list[list.length - 1])}.`
                : ""}
          </p>
          <p>Here {f.n === 4 ? "a⁴ = a + 1" : f.n === 5 ? "a⁵ = a² + 1" : "a⁶ = a + 1"}.</p>
        </div>
      </div>
    </>
  );
}
