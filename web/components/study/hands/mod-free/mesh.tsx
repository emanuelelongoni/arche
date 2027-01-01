"use client";

import { useRef, useState } from "react";
import { Choose, Grip, signed } from "../kit";
import { clamp } from "../numbers";
import { gcd, upTo } from "../ring-quotient/integers";
import { det, names, onLine, payable, type Pair } from "./free";

const GIVEN: { name: string; u: Pair; v: Pair }[] = [
  { name: "(3, 1) and (1, 1)", u: [3, 1], v: [1, 1] },
  { name: "(1, 2) and (1, 3)", u: [1, 2], v: [1, 3] },
  { name: "(2, 0) and (0, 1)", u: [2, 0], v: [0, 1] },
  { name: "(2, 1) and (−2, −1)", u: [2, 1], v: [-2, -1] },
];
const [U, X0, Y0] = [44, 280, 200];
const px = (x: number) => X0 + x * U;
const py = (y: number) => Y0 - y * U;
const ALL: Pair[] = upTo(11).flatMap((i) => upTo(9).map((j): Pair => [i - 5, j - 4]));
const at = ([x, y]: Pair) => `(${signed(x)}, ${signed(y)})`;

/** Two coins, each worth a pair of integers: which pairs they pay, and in how many ways. */
export default function Mesh() {
  const [{ u, v }, set] = useState<{ u: Pair; v: Pair }>(GIVEN[0]);
  const [w, aim] = useState<Pair>([2, 3]);
  const svg = useRef<SVGSVGElement>(null);
  const D = det(u, v);
  const [p, q] = names(u, v, w);
  const paid = (z: Pair) => payable(u, v, z);
  const cut = (x: number, y: number): Pair => [clamp(Math.round(x), -5, 5), clamp(Math.round(y), -4, 4)];
  const grip = (z: Pair, on: (z: Pair) => void, kind: "a" | "b", label: string) => <Grip svg={svg} x={px(z[0])} y={py(z[1])} now={z[0]} min={-5} max={5} says={at(z)} kind={kind} label={label} move={(x, y) => on(cut((x - X0) / U, (Y0 - y) / U))} nudge={(d, up) => on(cut(z[0] + (up ? 0 : d), z[1] + (up ? d : 0)))} />;
  const whole = Math.abs(D) === 1;
  const line = D ? null : onLine(u, v);
  return (
    <>
      <p>Pull the two coins, the dark points, and the bill, the ringed one. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => at(g.u) === at(u) && at(g.v) === at(v))} on={(i) => set(GIVEN[i])} label="Two coins to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 560 400" className="art art--square" role="group" aria-label={`The pairs that ${at(u)} and ${at(v)} pay`}>
          {ALL.map((z) => {
            const on = paid(z);
            return <circle key={z.join()} cx={px(z[0])} cy={py(z[1])} r={on ? 5 : 4} className={on ? "found" : "hole"} />;
          })}
          <path d={`M${px(u[0])} ${py(u[1])}L${px(0)} ${py(0)}L${px(v[0])} ${py(v[1])}`} className="hop hop-a" />
          {grip(w, aim, "b", "The bill")}
          {grip(u, (z) => set({ u: z, v }), "a", "The first coin")}
          {grip(v, (z) => set({ u, v: z }), "a", "The second coin")}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
          <p className="big">{!D ? "The two coins are no basis." : whole ? "The two coins are a basis." : "They leave gaps."}</p>
          <p>
            {!D
              ? line
                ? `They lie on one line with (0, 0). They are ${signed(line.r)} times and ${signed(line.s)} times ${at(line.e)}, the shortest pair of integers on this line. So what is paid are the multiples of ${at(line.step)}, for ${line.h} is the greatest common divisor of ${signed(line.r)} and ${signed(line.s)}. The bill (0, 0) is also ${signed(line.zero[0])} times the first and ${signed(line.zero[1])} times the second, and one can add any multiple of this to a payment. So nothing that is paid is paid in one way only.`
                : "Both are worth (0, 0). So only (0, 0) is paid, and any number of the two coins pays it."
              : whole
                ? "Every pair is paid, in exactly one way."
                : `The filled points are paid, each in one way. The hollow ones are not paid at all. The equations for a bill (x, y) have exactly one solution in fractions, with the denominator ${Math.abs(D)}. The bill is paid if both fractions are integers.`}
          </p>
          <p>
            The bill {at(w)}{" "}
            {!D
              ? paid(w)
                ? "can be paid, in infinitely many ways."
                : "cannot be paid."
              : p % D === 0 && q % D === 0
                ? `is ${signed(p / D || 0)} times the first and ${signed(q / D || 0)} times the second.`
                : `would need ${over(p, D)} times the first and ${over(q, D)} times the second.`}
          </p>
        </div>
      </div>
    </>
  );
}
const over = (p: number, D: number) => {
  const g = gcd(p, D);
  const [a, b] = [(p / g) * Math.sign(D), Math.abs(D) / g];
  return b === 1 ? signed(a || 0) : `${signed(a)}/${b}`;
};
