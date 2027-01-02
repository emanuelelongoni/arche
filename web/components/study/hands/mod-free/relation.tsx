"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { combine, euclid, minus } from "../ring-quotient/integers";
import { onCoins } from "./free";

const GIVEN = [
  { a: 2, b: 3, u: 10, v: 15 },
  { a: 2, b: 3, u: 10, v: 14 },
  { a: 6, b: 10, u: 9, v: 15 },
  { a: 1, b: 5, u: 4, v: 20 },
];
const times = (k: number) => (k < 0 ? `(${minus(k)})` : k);

/** Two integers as generators, and two images: is there a linear map? One relation decides whether there is a map on the multiples of g = gcd(a, b). It extends to all integers only if g also divides the image of g. */
export default function Relation() {
  const [{ a, b, u, v }, set] = useState(GIVEN[1]);
  const [g, s, t] = euclid(a, b);
  const [p, q] = [b / g, a / g];
  const w = onCoins(a, b, u, v);
  const num = (k: number, min: number, max: number, label: string, on: (x: number) => void) => <Scrub value={k} min={min} max={max} label={label} on={on} />;
  return (
    <>
      <p>
        My generators are {num(a, 1, 12, "The first generator", (x) => set({ a: x, b, u, v }))} and {num(b, 1, 12, "The second generator", (x) => set({ a, b: x, u, v }))}. They generate the multiples of {g}{g === 1 && ", which are all integers"}. I want a linear map from there to the integers that sends the first to {num(u, -30, 30, "The first image", (x) => set({ a, b, u: x, v }))} and the second to {num(v, -30, 30, "The second image", (x) => set({ a, b, u, v: x }))}.
      </p>
      <Choose names={GIVEN.map((x) => `${x.a} ↦ ${x.u}, ${x.b} ↦ ${x.v}`)} at={GIVEN.findIndex((x) => x.a === a && x.b === b && x.u === u && x.v === v)} on={(i) => set(GIVEN[i])} label="Generators and images to begin with" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
        <p>
          The relations between {a} and {b} are the multiples of ({p}, −{q}). For {p} · {a} − {q} · {b} = 0, and if x · {a} + y · {b} = 0, then {q}x = −{p}y. A common divisor of {p} and {q}, multiplied by {g}, divides {a} and {b}, so it is 1 or −1. Hence {p} divides x, say x = {p}k, and then y = −{q}k. The images have to satisfy the relation:{" "}
          <span style={{ whiteSpace: "nowrap" }}>
            {p} · {times(u)} − {q} · {times(v)} = {signed(p * u - q * v)}.
          </span>
        </p>
        <p className="big">{w === null ? "There is no such map." : "There is exactly one such map."}</p>
        <p>
          {w === null
            ? `The number ${a * p} has two names: ${p} times the first generator, and ${q} times the second. By the first name it would go to ${minus(p * u)}, by the second to ${minus(q * v)}.`
            : `It must send ${combine(s, a, t, b)} = ${g} to ${combine(s, u, t, v)} = ${minus(w)}. Then ${a} = ${q} · ${g} goes to ${q} · ${times(w)} = ${minus(q * w)} and ${b} = ${p} · ${g} to ${p} · ${times(w)} = ${minus(p * w)}, as it should${g === 1 ? `. So every k goes to ${w === 1 ? "k" : w === -1 ? "−k" : `${minus(w)}k`}` : `. ${w % g ? `It cannot be extended to all integers, for ${g} times the image of 1 would have to be ${minus(w)}` : `It can be extended to all integers, by 1 ↦ ${minus(w / g)}`}`}.`}
        </p>
      </div>
    </>
  );
}
