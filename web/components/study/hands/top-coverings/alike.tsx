"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { Net } from "./net";
import { all, cycles, exchange, onePiece, same } from "./shuffles.ts";
import "./coverings.css";

const SIX = all(3);
const NAMES = SIX.map((p) => (cycles(p) === "id" ? "nothing" : cycles(p)));
const AT: [number, number][] = [
  [320, 85],
  [430, 265],
  [210, 265],
];
const find = (s: string) => NAMES.indexOf(s);

/** Three sheets over two touching rings, and their symmetries. */
export default function Alike() {
  const [a, setA] = useState(find("(1 2)"));
  const [b, setB] = useState(find("(2 3)"));
  const gens = [SIX[a], SIX[b]];
  const good = exchange(gens);
  const whole = onePiece(gens);
  const normal = whole && good.length === 3;
  return (
    <>
      <p>Three sheets over two rings that touch. Choose what the loop a (full lines) and the loop b (broken lines) do with the sheets.</p>
      <Choose names={NAMES.map((n) => `a: ${n}`)} at={a} on={setA} label="What a does" />
      <Choose names={NAMES.map((n) => `b: ${n}`)} at={b} on={setB} label="What b does" />
      <svg viewBox="0 0 640 360" className="art cov" role="img" aria-label="Three knots with wires between them">
        <Net at={AT} a={SIX[a]} b={SIX[b]} names={["1", "2", "3"]} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.6em" } as React.CSSProperties}>
        <p className="big">Can be exchanged with a and b: {good.length === 1 ? "only the identity" : SIX.map((p, i) => (good.some((g) => same(g, p)) ? (NAMES[i] === "nothing" ? "the identity" : NAMES[i]) : "")).filter(Boolean).join(", ")}</p>
        <p>{!whole ? "The space above falls into pieces. For this case the theorem says nothing." : normal ? "So there are three symmetries. All sheets are alike, and the covering is normal." : "Only the symmetry that moves nothing is left. The sheets are not alike, although loops lead from each to each."}</p>
      </div>
    </>
  );
}
