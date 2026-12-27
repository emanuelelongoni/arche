"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { OTHER, SWING, digits, dimension, product, up } from "./units";
import "./observers.css";

const GIVEN = [
  { name: "the thread and g", c: [0, 1, 1, 0, 0] },
  { name: "the swing itself", c: [2, -1, 1, 0, 0] },
  { name: "thick or thin", c: [0, -1, 0, 0, 1] },
  { name: "with the mass", c: [2, -1, 1, 1, 0] },
];
const NAMES = ["time of a swing", "length", "pull of the Earth", "mass", "thickness of the keys"];

/** A product of powers of the five quantities of a swing. Is it a pure number? */
export default function OwnProduct() {
  const [c, set] = useState(GIVEN[0].c);
  const of = dimension(c);
  const pure = of.every((x) => x === 0);
  const none = c.every((x) => x === 0);
  const [p, q] = [c[2], c[4]];
  const part = (s: string, n: number) => (n ? (n === 1 ? s : `(${s})${up(n)}`) : "");
  return (
    <>
      <p>Build a product from the five quantities of a swing. Pull the exponents until no unit is left.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.c.join() === c.join())} on={(i) => set(GIVEN[i].c)} label="A product to begin with" />
      <p className="obs-power">
        {SWING.map((s, i) => (
          <span key={s.sign}>
            {i > 0 && "· "}
            <i>{s.sign}</i>
            <sup>
              <Scrub value={c[i]} min={-4} max={4} px={16} label={`Exponent of the ${NAMES[i]}`} on={(v) => set((o) => o.map((x, j) => (j === i ? v : x)))} />
            </sup>
          </span>
        ))}
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
        <p>
          For a swing of one metre it is {digits(product(c, [1, 1, 1]))} in metres, seconds and kilograms, and {digits(product(c, OTHER))} in feet, minutes and grams.
        </p>
        <p className="big">{pure ? "A pure number." : `Its dimension is (${of.map(signed).join(", ")}).`}</p>
        <p>
          {none
            ? "All exponents are 0. This is always possible, and it says nothing."
            : pure
              ? `It is ${[part("T²g/l", p), part("d/l", q)].filter(Boolean).join(" · ")}. Every pure number that you can build here is made of T²g/l and d/l. These are the two of the count 5 − 3.`
              : c[3]
                ? "The mass alone knows of the kilogram. As long as it is there, nothing can take its unit away, so in a pure number its exponent is 0."
                : of[1]
                  ? "A unit of time is left. T and g know of the second, and T² takes away what g brings."
                  : "A unit of length is left. Use l or d to take it away."}
        </p>
      </div>
    </>
  );
}
