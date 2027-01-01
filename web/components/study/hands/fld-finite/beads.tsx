"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { FIELDS, mul, name, orbits, polynomial, power, written } from "./gf";
import { coordinates, exponentDigits, fromCoordinates, fromExponentDigits, normalExponent } from "./words";
import "./finite.css";

const SIZES = [8, 16, 64];

function Ring({ d, label, title, on }: { d: number[]; label: string; title: string; on: (i: number) => void }) {
  const n = d.length;
  // The word is read clockwise from the top: the first digit is the last one of the list.
  return (
    <figure className="fin__fig">
      <svg viewBox="0 0 180 170" role="group" aria-label={label}>
        <circle cx={90} cy={86} r={58} className="fin__ring" />
        {d.map((c, i) => {
          const t = (2 * Math.PI * (n - 1 - i)) / n;
          const [x, y] = [90 + 58 * Math.sin(t), 86 - 58 * Math.cos(t)];
          return (
            <g key={i} className="fin__bead" role="button" tabIndex={0} aria-pressed={c === 1} aria-label={`Bead ${n - i} of ${n}`} onClick={() => on(i)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), on(i))}>
              <circle cx={x.toFixed(1)} cy={y.toFixed(1)} r={24} className="hit" />
              <circle cx={x.toFixed(1)} cy={y.toFixed(1)} r={15} className={c ? "fin__root fin__root--0" : "fin__root fin__root--none"} />
              <text x={x.toFixed(1)} y={(y + 6).toFixed(1)} className={c ? "fin__word fin__word--on" : "fin__word"}>
                {c}
              </text>
            </g>
          );
        })}
      </svg>
      <figcaption>{title}</figcaption>
    </figure>
  );
}

/** One element on two rings of beads: the digits of its exponent, and its coordinates in a basis that squaring rotates. */
export default function Beads() {
  const [i, setI] = useState(0);
  const [x, setX] = useState(2);
  const f = FIELDS[SIZES[i]];
  const e = normalExponent(f);
  const b = power(f, 2, e);
  const [k, c] = [exponentDigits(f, x), coordinates(f, b, x)];
  const flip = (d: number[], j: number) => d.map((v, l) => (l === j ? 1 - v : v));
  const orbit = orbits(f).find((o) => o.includes(x))!;
  const no = k.reduce((s, v, j) => s + v * 2 ** j, 0);
  return (
    <>
      <Choose names={SIZES.map((s) => `${s} elements`)} at={i} on={(j) => (setI(j), setX(2))} label="How many elements the field has" />
      <p>Both rings show the same element. Read each one clockwise from the top. Press a bead to change it, or square the element.</p>
      <div className="duo">
        <div className="fin__two">
          <Ring d={k} label="The digits of the exponent" title="Digits of the exponent" on={(j) => setX(fromExponentDigits(f, flip(k, j)))} />
          <Ring d={c} label="The coordinates" title="Coordinates" on={(j) => setX(fromCoordinates(f, b, flip(c, j)))} />
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            {name(f, x)}
            {x > 2 && (
              <>
                {" "}
                = a<sup>{no}</sup>
              </>
            )}
          </p>
          <p>
            <button type="button" className="fin__go" onClick={() => setX(mul(f, x, x))}>
              Square it
            </button>
          </p>
          <p>Its polynomial is {written(polynomial(f, orbit), "X")}.</p>
          <p>
            {orbit.length === 1 ? "It is its own square, and both rings look the same after every turn." : `After ${orbit.length} squarings it is back.`}
          </p>
        </div>
      </div>
      <p className="fin__small">
        Here {f.n === 3 ? "a³ = a + 1" : f.n === 4 ? "a⁴ = a + 1" : "a⁶ = a + 1"}, and the basis is made of b = a<sup>{e}</sup>, b² {f.n > 3 ? "and so on, each the square of the one before" : "and b⁴"}.
      </p>
    </>
  );
}
