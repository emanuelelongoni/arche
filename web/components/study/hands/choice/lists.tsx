"use client";

import { useState } from "react";
import "./choice.css";

const LETTERS = [..."abcdefgh"];
const FIRST = ["c", "af", "gbe", "hdca"].map((w) => [...w]);

/** Four lists of one, two, three and four different elements, chosen at once, and what remains if repetitions are struck out. */
export default function Lists() {
  const [lists, set] = useState(FIRST);
  const next = (i: number, j: number) => {
    const own = lists[i];
    let k = LETTERS.indexOf(own[j]);
    do k = (k + 1) % LETTERS.length;
    while (own.includes(LETTERS[k]));
    set(lists.map((l, a) => (a === i ? l.map((x, b) => (b === j ? LETTERS[k] : x)) : l)));
  };
  const all = lists.flat();
  const left = [...new Set(all)];
  return (
    <div className="duo">
      <div className="lists">
        {lists.map((l, i) => (
          <div key={i} role="group" aria-label={`The list of person ${i + 1}`}>
            <span>{i + 1}</span>
            {l.map((x, j) => (
              <button key={j} type="button" onClick={() => next(i, j)} aria-label={`Person ${i + 1}, element ${j + 1}: ${x}. Change it`}>
                {x}
              </button>
            ))}
          </div>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="lists__row">
          {all.map((x, i) => (all.indexOf(x) < i ? <s key={i}>{x}</s> : <b key={i}>{x}</b>))}
        </p>
        <p className="big">{left.length} different elements remain.</p>
        <p>{left.length === 4 ? "Fewer there cannot be. The last list alone has four different ones." : "Can there be fewer? The four people know nothing of each other."}</p>
      </div>
    </div>
  );
}
