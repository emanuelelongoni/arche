"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { cubic, realRoots, wholeRoots } from "./draw";
import "./draw.css";

const STARTS = [
  { name: "two ladders", c: [-2, -5, 10, -5] },
  { name: "x⁴ − 2", c: [0, 0, 0, -2] },
  { name: "x⁴ − 4x − 1", c: [0, 0, -4, -1] },
  { name: "x⁴ − 4x + 1", c: [0, 0, -4, 1] },
];
const term = (k: number, x: string, first = false) => (k === 0 ? "" : `${first ? (k < 0 ? "−" : "") : k < 0 ? " − " : " + "}${Math.abs(k) === 1 && x ? "" : Math.abs(k)}${x}`);

/** A cubic decides whether the real roots of a quartic can be drawn. */
export default function Quartic() {
  const [c, setC] = useState(STARTS[0].c);
  const [a, b, g, d] = c;
  const f = [d, g, b, a, 1];
  const roots = realRoots(f);
  const whole = wholeRoots(f);
  const odd = roots.filter((x) => !whole.some((w) => Math.abs(w - x) < 1e-7));
  const h = cubic(a, b, g, d);
  const theta = wholeRoots(h);
  const put = (i: number) => (v: number) => setC(c.map((x, j) => (j === i ? v : x)));
  const show = (x: number) => (Number.isInteger(x) ? signed(x) : `${signed(Math.round(x * 1000) / 1000)}…`);
  return (
    <>
      <Choose names={STARTS.map((s) => s.name)} at={STARTS.findIndex((s) => s.c.join() === c.join())} on={(i) => setC(STARTS[i].c)} label="An equation" />
      <p className="drw__eq">
        x⁴ + <Scrub value={a} min={-9} max={9} label="The coefficient of x³" on={put(0)} /> x³ + <Scrub value={b} min={-9} max={9} label="The coefficient of x²" on={put(1)} /> x² +{" "}
        <Scrub value={g} min={-12} max={12} label="The coefficient of x" on={put(2)} /> x + <Scrub value={d} min={-9} max={9} label="The constant coefficient" on={put(3)} /> = 0
      </p>
      <div aria-live="polite">
        <p>{roots.length ? `Real solutions: ${roots.map((x) => show(whole.find((w) => Math.abs(w - x) < 1e-7) ?? x)).join(", ")}` : "There is no real solution."}</p>
        <p>
          The cubic: Y³{term(h[2], "Y²")}
          {term(h[1], "Y")}
          {term(h[0], "")}. {theta.length ? `It has the rational ${theta.length > 1 ? "roots" : "root"} ${theta.map(signed).join(", ")}.` : "It has no rational root."}
        </p>
        <p className="big">
          {roots.length === 0
            ? "Nothing to draw."
            : odd.length === 0
              ? "All real solutions are rational."
              : theta.length
                ? "Every real solution can be drawn."
                : `${odd.length === roots.length ? "No real solution" : "No irrational real solution"} can be drawn.`}
        </p>
      </div>
    </>
  );
}
