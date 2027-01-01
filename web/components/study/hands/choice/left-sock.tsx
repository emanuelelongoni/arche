"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { leads, N, NUMBERS, residue } from "./socks";
import "./choice.css";

/** The set x + (1/n)Z and its mirror image, and which of the two has the first number to the right of 0. */
export default function LeftSock() {
  const [i, setI] = useState(0);
  const [n, setN] = useState(1);
  const { name, x } = NUMBERS[i];
  const r = residue(x, n);
  const own = leads(x, n);
  // The segment shown runs from 0 to 1.
  const at = (v: number) => 20 + 600 * v;
  const marks = (first: number) => Array.from({ length: n }, (_, k) => at(first + k / n));
  const tall = n > 24 ? 9 : 13;
  return (
    <>
      <div className="hands__acts">
        <Choose label="The number x" names={NUMBERS.map((m) => `x = ${m.name}`)} at={i} on={setI} />
      </div>
      <p>
        The steps are 1 divided by <Scrub label="The number n" min={1} max={N} value={n} on={setN} />. Drag the number, or halve the steps.
      </p>
      <div className="hands__acts">
        <button type="button" className="drill__link" onClick={() => setN(2 * n > N ? 1 : 2 * n)}>
          {2 * n > N ? "Back to whole steps" : "Halve the steps"}
        </button>
      </div>
      <svg viewBox="0 0 640 128" className="art socks" role="img" aria-label={`From 0 to 1, the numbers of both sets for steps of 1 divided by ${n}`}>
        <path className="weave__mark" d="M20 52H620M20 42V62M620 42V62" stroke="var(--ink-3)" />
        {marks(r).map((v, k) => (
          <path key={k} className="socks__own" d={`M${v} ${52 - tall - (k || !own ? 0 : 10)}V52`} />
        ))}
        {marks(1 / n - r).map((v, k) => (
          <path key={k} className="socks__mirror" d={`M${v} 52V${52 + tall + (k || own ? 0 : 10)}`} />
        ))}
        <text x="20" y="92">
          0
        </text>
        <text x="620" y="92">
          1
        </text>
        {Array.from({ length: N }, (_, k) => (
          <rect key={k} className={leads(x, k + 1) ? "socks__own-cell" : "socks__mirror-cell"} x={20 + 15 * k} y="108" width="13" height="13" rx="3" data-now={k + 1 === n || undefined} data-later={k + 1 > n || undefined} />
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">
          {n === 1 ? "With whole steps" : `With steps of 1⁄${n}`} the set of <span className={own ? "socks__name-own" : "socks__name-mirror"}>{own ? name : `−${name}`}</span> comes first.
        </p>
        <p>Its first number stands about {(own ? r * n : 1 - r * n).toFixed(3)} of a step after 0.</p>
        <p>Above the line stand the numbers of the set of {name}, and below it those of the set of −{name}. The small squares keep who was first for the steps so far.</p>
      </div>
    </>
  );
}
