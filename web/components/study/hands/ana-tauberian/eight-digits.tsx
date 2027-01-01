"use client";

import { useState } from "react";
import { more, plainly, signed } from "./values";
import "./values.css";

const minus = (v: number) => String(v).replace("-", "−");

/** Eight binary digits that can be turned, read in two ways. */
export default function EightDigits() {
  const [bits, set] = useState<boolean[]>([true, true, true, false, false, false, false, false]);
  const ones = bits.flatMap((b, k) => (b ? [2 ** k] : []));
  const [p, s] = [plainly(bits), signed(bits)];
  return (
    <>
      <p>Here is such a number. Turn its digits, or add 1 and see what the machine does.</p>
      <div className="digits" role="group" aria-label="Eight binary digits">
        {[...bits.keys()].reverse().map((k) => (
          <button key={k} type="button" className="digit" aria-pressed={bits[k]} aria-label={`The digit for ${2 ** k}`} onClick={() => set(bits.map((b, j) => (j === k ? !b : b)))}>
            <span>{bits[k] ? 1 : 0}</span>
            <small>{2 ** k}</small>
          </button>
        ))}
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" onClick={() => set(more(bits))}>Add 1</button>
        <button type="button" className="drill__link" onClick={() => set(bits.map(() => true))}>All digits 1</button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p>As a sum it is {ones.length ? ones.join(" + ") : 0}{ones.length > 1 && ` = ${p}`}.</p>
        <p className="big">The machine reads {minus(s)}.</p>
        <p>{s === -1 ? "Add 1, and every digit becomes 0." : s < 0 ? `Together with ${-s} it would make 256, and the machine keeps only eight digits of that: 0.` : p === 0 ? "All digits are 0. If you came here from eight ones, the 1 that was carried fell out on the left." : "The first digit is 0, so both readings agree."}</p>
      </div>
    </>
  );
}
