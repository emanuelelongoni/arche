"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub, signed } from "../kit";
import { constants, degree, type Pair, type Poly } from "./polynomials";
import { Polynomial } from "./parts";

const GIVEN: { name: string; s: Pair }[] = [
  { name: "from above", s: [[[1, 0, 1], [0, 0, 1]], [[0, 0, 1], [-1, 0, 1]]] },
  { name: "x″ = y, y″ = x", s: [[[0, 0, 1], [-1, 0, 0]], [[-1, 0, 0], [0, 0, 1]]] },
  { name: "x′ = y, y′ = x + y", s: [[[0, 1, 0], [-1, 0, 0]], [[-1, 0, 0], [-1, 1, 0]]] },
];
const MARKS = ["", "′", "″"];
const same = (a: Pair, b: Pair) => a.flat(2).join() === b.flat(2).join();

/** Two equations for two functions, with coefficients in the reader's hand, and how many constants are free. */
export default function Constants() {
  const [s, put] = useState<Pair>(GIVEN[0].s);
  const { det, free, orders, topDet } = constants(s);
  const set = (i: number, j: number, k: number, v: number) => put(s.map((r, a) => r.map((p, b) => (a === i && b === j ? p.map((c, d) => (d === k ? v : c)) : p)) as unknown as readonly [Poly, Poly]));
  const total = orders.map((o) => Math.max(0, o)).reduce((a, b) => a + b, 0);
  return (
    <>
      <p>Pull the numbers in the two equations, or begin with one of these systems.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.s, s))} on={(i) => put(GIVEN[i].s)} label="A system to begin with" />
      {s.map((r, i) => (
        <p key={i} className="mg-eq">
          {r.flatMap((p, j) =>
            [2, 1, 0].map((k) => (
              <span key={`${j} ${k}`}>
                {(j > 0 || k < 2) && " + "}
                <Scrub value={p[k] ?? 0} min={-2} max={2} px={18} label={`Equation ${i + 1}: number before ${"xy"[j]}${["", " prime", " double prime"][k]}`} on={(v) => set(i, j, k, v)} />
                <i> {"xy"[j]}</i>
                {MARKS[k]}
              </span>
            )),
          )}
          <span> = 0</span>
        </p>
      ))}
      <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
        <p>
          The determinant is <Polynomial p={det} x="D" />.
        </p>
        <p className="big">{free < 0 ? "Whole functions are free, and not only constants." : free ? `${free} ${free === 1 ? "constant is" : "constants are"} free.` : "No constant is free. Only x = 0, y = 0 is left."}</p>
        <p>
          {free < 0
            ? "The determinant is 0. So in the diagonal form some unknown is under no condition."
            : free === total
              ? `The orders are ${orders[0]} and ${orders[1]}, and here one may add them. The highest coefficients of the two equations have the determinant ${signed(topDet)}.`
              : `The orders are ${orders[0]} and ${orders[1]}. Their sum is ${total}, but the highest coefficients of the two equations have the determinant 0. So highest terms cancel.`}
        </p>
        <p className="lab">The degree of the determinant is {degree(det) < 0 ? "not defined here" : degree(det)}.</p>
      </div>
    </>
  );
}
