"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { products, sums } from "./small";
import "../geo-helly/helly.css";
import "./incidence.css";

const CHOICE = [...Array.from({ length: 28 }, (_, i) => i + 1), 30, 32, 36, 40, 48, 64, 72, 96, 128, 256, 512];
const GIVEN = [
  { name: "steps", a: [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] },
  { name: "factors", a: [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] },
  { name: "none", a: [] as number[] },
];

/** Ten numbers of the reader's choice, with their sums and products. */
export default function OwnNumbers() {
  const [a, set] = useState(GIVEN[0].a);
  const [s, p] = [sums(a), products(a)];
  const full = (a.length * (a.length + 1)) / 2;
  const flip = (x: number) => set(a.includes(x) ? a.filter((y) => y !== x) : [...a, x].sort((u, w) => u - w));
  return (
    <>
      <p>Choose ten numbers.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String(g.a) === String(a))} on={(i) => set(GIVEN[i].a)} label="Numbers to begin with" />
      <div className="picks" role="group" aria-label="The numbers">
        {CHOICE.map((x) => (
          <button key={x} type="button" aria-pressed={a.includes(x)} onClick={() => flip(x)}>
            {x}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as CSSProperties}>
        <p className="big">
          {s} {s === 1 ? "sum" : "sums"}, {p} {p === 1 ? "product" : "products"}.
        </p>
        <p>
          You have {a.length} {a.length === 1 ? "number" : "numbers"}, so there could be up to {full} of each.{" "}
          {a.length === 10 && (s < 42 && p < 42 ? "Fewer than 42 of each: you have solved it." : s < 42 ? "There are too many products." : p < 42 ? "There are too many sums." : "There are too many of both.")}
          {a.length > 10 && `Take away ${a.length - 10}.`}
          {a.length < 10 && a.length > 0 && `Take ${10 - a.length} more.`}
        </p>
      </div>
    </>
  );
}
