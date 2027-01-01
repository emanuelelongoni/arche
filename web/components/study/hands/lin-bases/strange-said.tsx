"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import { dec } from "../numbers";

/** The value of the strange function at a number m + n√2 of the reader's choice. */
export default function StrangeSaid() {
  const [{ m, n }, set] = useState({ m: 7, n: -5 });
  const x = m + n * Math.SQRT2;
  const it = (
    <>
      {m || !n ? signed(m) : ""}
      {n ? `${m ? (n < 0 ? " − " : " + ") : n < 0 ? "−" : ""}${Math.abs(n) === 1 ? "" : Math.abs(n)}√2` : ""}
    </>
  );
  return (
    <p>
      So <i>f</i>(
      <Scrub value={m} min={-99} max={99} px={6} label="The whole number m" on={(v) => set({ m: v, n })} /> {n < 0 ? "−" : "+"} <Scrub value={n} min={-70} max={70} px={6} label="The whole number n" show={(v) => Math.abs(v)} on={(v) => set({ m, n: v })} />
      √2) = {signed(m)}. But {it} is {n ? "about " : ""}
      {n ? dec(x, Math.abs(x) < 0.1 ? 3 : 2) : signed(m)}.
    </p>
  );
}
