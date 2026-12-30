"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { common, left, sizes } from "./sizes";
import "./finite.css";

const CASES = [
  [2, 4],
  [2, 6],
  [3, 4],
  [2, 8],
] as const;

/** The reader tries to use up all elements that are not in the centre by classes of the allowed sizes. */
export default function Classes() {
  const [i, setI] = useState(1);
  const [taken, take] = useState<number[]>([]);
  const [q, n] = CASES[i];
  const all = sizes(q, n);
  const rest = left(q, n, taken);
  const g = common(q, n);
  const change = (k: number, by: number) => take(all.map((_, j) => Math.max(0, (taken[j] ?? 0) + (j === k ? by : 0))));
  const total = q ** n - q;
  const stuck = rest >= 0 && all.every(({ size }) => size > rest);
  return (
    <>
      <Choose names={CASES.map(([q, n]) => <span key={q ** n}>{q}<sup>{n}</sup> elements</span>)} at={i} on={(k) => (setI(k), take([]))} label="The number of all elements" />
      <p>
        {q ** n} elements, of which {q} commute with all. The other {total} must be used up by classes. Try it.
      </p>
      <div className="fin__rows">
        {all.map(({ d, size }, k) => (
          <div key={d} className="fin__row">
            <button type="button" className="fin__go" aria-label={`One class of ${size} less`} disabled={!taken[k]} onClick={() => change(k, -1)}>
              −
            </button>
            <button type="button" className="fin__go" aria-label={`One class of ${size} more`} disabled={size > rest} onClick={() => change(k, 1)}>
              +
            </button>
            <span>
              {taken[k] ?? 0} {taken[k] === 1 ? "class" : "classes"} of {size}
            </span>
          </div>
        ))}
      </div>
      <div className="fin__bar" aria-hidden="true">
        {all.map(({ d, size }, k) => (
          <i key={d} className={`fin__part fin__part--${k}`} style={{ width: `${(100 * size * (taken[k] ?? 0)) / total}%` }} />
        ))}
      </div>
      <div aria-live="polite">
        <p className="big">{rest} left over.</p>
        <p>
          {stuck
            ? `No class fits any more. ${all.length > 1 ? "Take some back and try another mixture." : ""} `
            : ""}
          {stuck && `Each size is a multiple of ${g}. But ${total} is not.`}
        </p>
      </div>
    </>
  );
}
