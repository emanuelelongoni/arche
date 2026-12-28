"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { combine, euclid, gcd, minus } from "../ring-quotient/integers";
import { onCoins } from "./free";

const GIVEN = [
  { a: 2, b: 3, u: 10, v: 15 },
  { a: 2, b: 3, u: 10, v: 14 },
  { a: 6, b: 10, u: 9, v: 15 },
  { a: 1, b: 5, u: 4, v: 20 },
];
const times = (k: number) => (k < 0 ? `(${minus(k)})` : k);

/** Two integers as generators, and two images: is there a linear map? One relation decides. */
export default function Relation() {
  const [{ a, b, u, v }, set] = useState(GIVEN[1]);
  const [g, s, t] = euclid(a, b);
  const [p, q] = [b / g, a / g];
  const w = onCoins(a, b, u, v);
  const num = (k: number, min: number, max: number, label: string, on: (x: number) => void) => <Scrub value={k} min={min} max={max} label={label} on={on} />;
  return (
    <>
      <p>
        My generators are {num(a, 1, 12, "The first generator", (x) => set({ a: x, b, u, v }))} and {num(b, 1, 12, "The second generator", (x) => set({ a, b: x, u, v }))}. I want a linear map that sends the first to {num(u, -30, 30, "The first image", (x) => set({ a, b, u: x, v }))} and the second to {num(v, -30, 30, "The second image", (x) => set({ a, b, u, v: x }))}.
      </p>
      <Choose names={GIVEN.map((x) => `${x.a} ↦ ${x.u}, ${x.b} ↦ ${x.v}`)} at={GIVEN.findIndex((x) => x.a === a && x.b === b && x.u === u && x.v === v)} on={(i) => set(GIVEN[i])} label="Generators and images to begin with" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
        <p>
          The relations between {a} and {b} are the multiples of ({p}, −{q}), for {p} · {a} − {q} · {b} = 0. The images have to satisfy it:{" "}
          <span style={{ whiteSpace: "nowrap" }}>
            {p} · {times(u)} − {q} · {times(v)} = {signed(p * u - q * v)}.
          </span>
        </p>
        <p className="big">{w === null ? "There is no such map." : "There is exactly one such map."}</p>
        <p>
          {w === null
            ? `The number ${a * p} has two names, ${p} · ${a} and ${q} · ${b}. By the first it would go to ${minus(p * u)}, by the second to ${minus(q * v)}.`
            : `It sends ${combine(s, a, t, b)} = ${g} to ${minus(w)}${g === 1 ? `, and so every k to ${w === 1 ? "k" : w === -1 ? "−k" : `${minus(w)}k`}` : `. It is defined on the multiples of ${gcd(a, b)}, for these are what ${a} and ${b} generate`}.`}
        </p>
      </div>
    </>
  );
}
