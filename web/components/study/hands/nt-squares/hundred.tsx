"use client";

import { useState } from "react";
import { times, twoSquares } from "./squares";
import "./squares.css";

const PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
const NUMBERS = Array.from({ length: 50 }, (_, i) => i + 1);

/** The numbers up to 50. A chosen prime strikes the numbers that contain it an odd number of times. */
export default function Hundred() {
  const [on, setOn] = useState<number[]>([]);
  const struck = (n: number) => on.some((q) => times(n, q) % 2);
  const open = NUMBERS.filter((n) => !twoSquares(n) && !struck(n));
  const wrong = NUMBERS.filter((n) => twoSquares(n) && struck(n));
  return (
    <>
      <p>Filled numbers are sums of two squares. A prime that you choose strikes all numbers in which it occurs an odd number of times. Strike all empty numbers and no filled one.</p>
      <div className="sq__grid" role="img" aria-label={`The numbers from 1 to 50. Struck: ${NUMBERS.filter(struck).join(", ") || "none"}`}>
        {NUMBERS.map((n) => (
          <span key={n} data-on={twoSquares(n) || undefined} data-struck={struck(n) || undefined}>
            {n}
          </span>
        ))}
      </div>
      <div className="choose sq__primes" role="group" aria-label="Primes that strike">
        {PRIMES.map((q) => (
          <button key={q} type="button" aria-pressed={on.includes(q)} onClick={() => setOn(on.includes(q) ? on.filter((v) => v !== q) : [...on, q])}>
            {q}
          </button>
        ))}
      </div>
      <p aria-live="polite">
        {open.length === 0 && wrong.length === 0 ? "Every empty number is struck, and no filled one. What do the primes that you chose have in common?" : `${open.length} empty ${open.length === 1 ? "number is" : "numbers are"} not struck. `}
        {wrong.length > 0 && `Struck by mistake: ${wrong.slice(0, 6).join(", ")}${wrong.length > 6 ? ", …" : ""}.`}
      </p>
    </>
  );
}
