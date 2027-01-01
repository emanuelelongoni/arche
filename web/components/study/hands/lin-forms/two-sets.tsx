"use client";

import { Choose, Scrub } from "../kit";
import { say } from "../lin-det/parts";
import { PRIMES, mod, near } from "./conic";
import { own } from "./own-clock";
import "./two-sets.css";

/** The values of ax² and of c - by² on a clock, side by side. */
export default function TwoSets() {
  const { a, b, c, s: k } = own.use();
  const s = PRIMES[k];
  const all = Array.from({ length: s }, (_, i) => i);
  const [left, right] = [new Set(all.map((x) => mod(a * x * x, s))), new Set(all.map((y) => mod(c - b * y * y, s)))];
  const both = all.filter((v) => left.has(v) && right.has(v));
  const point = (v: number) => [all.find((x) => mod(a * x * x - v, s) === 0)!, all.find((y) => mod(c - b * y * y - v, s) === 0)!];
  // An example in which both numbers are different from 0, if there is one.
  const v = both.find((v) => point(v).every(Boolean)) ?? both[0];
  const [x, y] = point(v);
  const number = (which: "a" | "b" | "c", name: string, low: number) => <Scrub value={{ a, b, c }[which]} min={low} max={s - 1} px={18} label={name} on={(n) => own.set({ [which]: n })} />;
  return (
    <>
      <p>
        {number("a", "Coefficient of x squared", 1)} <i>x</i>² = {number("c", "The value that is wanted", 0)} − {number("b", "Coefficient of y squared", 1)} <i>y</i>², on the clock with
      </p>
      <Choose names={PRIMES} at={k} on={(i) => own.set({ s: i, a: Math.min(a, PRIMES[i] - 1), b: Math.min(b, PRIMES[i] - 1), c: Math.min(c, PRIMES[i] - 1) })} label="Hours" />
      <div className="twosets" role="img" aria-label={`The left side has the values ${[...left].sort((p, q) => p - q).join(", ")}, the right side ${[...right].sort((p, q) => p - q).join(", ")}`} style={{ "--n": s } as React.CSSProperties}>
        {all.map((v) => (
          <span key={v} data-left={left.has(v) || undefined} data-right={right.has(v) || undefined}>
            <i />
            <b>{v}</b>
            <i />
          </span>
        ))}
      </div>
      <div aria-live="polite" className="twosets__say">
        <p className="big">
          {left.size} values above and {right.size} below, but only {s} hours.
        </p>
        <p>
          {both.length === 1 ? "They meet at " : `They meet at ${both.length} places, for example at `}
          {v}. {say(`This gives *x* = ${near(x, s)} and *y* = ${near(y, s)}.`.replaceAll("-", "−"))} {!c && !x && !y ? (both.length === 1 ? "For the value 0 there is no other solution here." : "For the value 0 this solution is always there. But here there are others too.") : "However you choose the coefficients, the two sets cannot avoid each other."}
        </p>
      </div>
    </>
  );
}
