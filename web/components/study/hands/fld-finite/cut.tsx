"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { gcd } from "./gf";
import "./finite.css";

/** One cycle of roots, moved in steps of m: the reader sees into how many cycles it falls. */
export default function Cut() {
  const [n, setN] = useState(6);
  const [m, setM] = useState(2);
  const g = gcd(m, n);
  const [cx, cy, r] = [180, 130, 96];
  const at = (k: number, s = r) => [cx + s * Math.sin((2 * Math.PI * k) / n), cy - s * Math.cos((2 * Math.PI * k) / n)];
  const factors = g === 1 ? "one irreducible factor" : `${g} irreducible factors`;
  return (
    <>
      <p>
        An irreducible polynomial of degree <Scrub value={n} min={1} max={9} label="The degree" on={setN} /> over a field with q elements. Now the larger field has q
        <sup>
          <Scrub value={m} min={2} max={12} label="The exponent m" on={setM} />
        </sup>{" "}
        elements.
      </p>
      <div className="duo">
        <svg viewBox="0 0 360 260" className="art" role="img" aria-label={`${n} roots on a ring, in ${g} ${g === 1 ? "ring" : "rings"}`}>
          <circle cx={cx} cy={cy} r={r} className="fin__ring" />
          {Array.from({ length: n }, (_, k) => {
            if (m % n === 0) return null;
            const [[x, y], [u, v]] = [at(k), at(k + m)];
            return <path key={k} d={`M${x.toFixed(1)} ${y.toFixed(1)}L${u.toFixed(1)} ${v.toFixed(1)}`} className={`fin__way fin__way--${k % g}`} />;
          })}
          {Array.from({ length: n }, (_, k) => {
            const [x, y] = at(k);
            return <circle key={k} cx={x.toFixed(1)} cy={y.toFixed(1)} r={11} className={`fin__root fin__root--${k % g}`} />;
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            Over the larger field: {factors} of degree {n / g}.
          </p>
          <p>
            Raising to the power q goes one place round the ring. Raising to the power q<sup>{m}</sup> goes {m} {m === 1 ? "place" : "places"}.
          </p>
          <p>
            {n === 1
              ? "One root, and nothing to cut."
              : g === 1
                ? "The large steps still visit every root before they return."
                : g === n
                  ? "Every root stays where it is, so every root lies in the larger field."
                  : `The large steps visit only ${n / g} roots before they return.`}
          </p>
        </div>
      </div>
    </>
  );
}
