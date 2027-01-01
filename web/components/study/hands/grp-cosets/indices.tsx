"use client";

import type { CSSProperties } from "react";
import { Scrub, kept } from "../kit";
import { clock, upTo } from "./groups";
import { El } from "./parts";
import { gcd, lcm } from "./whole";
import { and, count } from "./said";

const Z = clock(1);
const own = kept({ a: 6, b: 10 });

/** H = aℤ and K = bℤ, both infinite: the cosets of H ∩ K in H, matched with the cosets of K that lie in H + K. */
export default function Indices() {
  const { a, b } = own.use();
  const [g, l] = [gcd(a, b), lcm(a, b)];
  const [n, all] = [l / a, b / g];
  const missed = upTo(b).filter((r) => r % g);
  return (
    <>
      <p>
        H = <Scrub value={a} min={1} max={12} label="H consists of the multiples of" on={(a) => own.set({ a })} />ℤ and K = <Scrub value={b} min={1} max={12} label="K consists of the multiples of" on={(b) => own.set({ b })} />ℤ, both with infinitely many elements.
      </p>
      <div className="cels cels--row">
        <div>
          {upTo(n).map((i) => (
            <El key={i} g={Z} x={0} look="on" under={<>→ {(a * i) % b}</>}>
              {a * i}
            </El>
          ))}
          {missed.map((r) => (
            <El key={`m${r}`} g={Z} x={0} look="out" under={<>{r}</>}>
              –
            </El>
          ))}
        </div>
      </div>
      <p className="lab ckey">
        Green: one member of each coset of H ∩ K = {l}ℤ in H, and below it the coset of K to which it goes, by its remainder modulo {b}.{missed.length > 0 && " In outline: the cosets of K that are missed."}
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.5em" } as CSSProperties}>
        <p className="big">
          {count(n, "coset")} on each side, and {all < b ? `${b - all} missed` : "none missed"}.
        </p>
        <p>
          The remainders {n > 1 ? "are all different. They are " : "that occur: "}
          {and(upTo(all).map((i) => i * g))}
          {g > 1 && b > g ? `, the multiples of ${g}` : ""}. So H + K = {g === 1 ? "ℤ" : `${g}ℤ`}, and [H : H ∩ K] = [H + K : K] = {n}. There are {b} cosets of K in all.
        </p>
      </div>
    </>
  );
}
