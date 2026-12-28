"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { gcd, mod } from "../ring-quotient/integers";
import { Matrix } from "../ring-free/matrix";
import type { Two } from "../ring-free/count";

const GIVEN: { name: string; t: number[] }[] = [
  { name: "odd on the diagonal", t: [5, -2, 4, 3, 1, 2] },
  { name: "odd beside it", t: [2, 3, 5, 4, 1, 0] },
  { name: "all odd", t: [3, 1, 1, 5, 1, 0] },
  { name: "determinant 0", t: [1, 3, 2, 6, 1, 0] },
];
const LABELS = ["First row, x", "First row, y", "Second row, x", "Second row, y", "First right side", "Second right side"];

const Part = ({ up, down }: { up: number; down: number }) => {
  const g = gcd(up, down) * Math.sign(down);
  const [a, b] = [up / g, down / g];
  return b === 1 ? (
    <>{signed(a)}</>
  ) : (
    <>
      {a < 0 && "−"}
      <span className="fr">
        <sup>{Math.abs(a)}</sup>⁄<sub>{b}</sub>
      </span>
    </>
  );
};

/** Two equations with whole numbers, the table modulo 2, and the solution. */
export default function OwnTable() {
  const [t, set] = useState(GIVEN[0].t);
  const [a, b, c, d, r, s] = t;
  const det = a * d - b * c;
  const [x, y] = [r * d - b * s, a * s - r * c];
  const odd = [x, y].every((v) => det && (det / gcd(v, det)) % 2);
  const at = (i: number) => <Scrub value={t[i]} min={-9} max={9} label={LABELS[i]} on={(v) => set(t.map((w, j) => (i === j ? v : w)))} />;
  const none = [a, b, c, d].every((v) => !v) ? r || s : x || y;
  return (
    <>
      <p>
        {at(0)} · <i>x</i> + {at(1)} · <i>y</i> = {at(4)}
        <br />
        {at(2)} · <i>x</i> + {at(3)} · <i>y</i> = {at(5)}
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => `${g.t}` === `${t}`)} on={(i) => set(GIVEN[i].t)} label="Equations to begin with" />
      <div className="matrices">
        <span>
          modulo 2: <Matrix of={[a, b, c, d].map((v) => mod(v, 2)) as Two} />
        </span>
        <span>determinant {signed(det)}</span>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">
          {det ? (
            <>
              <i>x</i> = <Part up={x} down={det} />, <i>y</i> = <Part up={y} down={det} />
            </>
          ) : none ? (
            "There is no solution."
          ) : (
            "There are infinitely many solutions."
          )}
        </p>
        <p>
          {det % 2
            ? "Modulo 2 the columns are a basis, so the determinant is odd. No denominator can be even, whatever stands on the right."
            : det
              ? `Modulo 2 the columns are no basis, and the determinant is even. ${odd ? "This time no denominator is even. With other numbers on the right one can be." : "Here an even denominator appears."}`
              : "Modulo 2 the columns are no basis, and here not even the fractions help: the determinant is 0."}
        </p>
      </div>
    </>
  );
}
