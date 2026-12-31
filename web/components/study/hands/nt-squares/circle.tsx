"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { alternating, crossings } from "./squares";
import "./squares.css";

/** The crossings in a disc, and the same number from the odd divisors. */
export default function Circle() {
  const [r, setR] = useState(10);
  const [d, setD] = useState(1);
  const n = r * r;
  const last = n - 1 + (n % 2);
  const u = 112 / (r + 0.5);
  const at = Math.min(d, last);
  const shown = 4 * alternating(n, at);
  let dots = "";
  for (let x = -r; x <= r; x++) for (let y = -r; y <= r; y++) if (x * x + y * y <= n && (x || y)) dots += `M${(x * u).toFixed(1)} ${(y * u).toFixed(1)}h0`;
  const terms = Array.from({ length: (at + 1) / 2 }, (_, i) => 2 * i + 1);
  return (
    <div className="duo">
      <svg viewBox="-125 -125 250 250" className="art sq__small" role="img" aria-label={`The ${crossings(r)} crossings besides the centre in a disc with the radius ${r}`}>
        <circle r={r * u} className="sq__disc" />
        <path d={dots} className="sq__dots" style={{ strokeWidth: Math.max(2.6, u * 0.34) }} />
        <path d="M-4 0H4M0 -4V4" className="sq__ring" />
      </svg>
      <div className="duo__say" style={{ "--say": "16em" } as React.CSSProperties}>
        <p>
          The radius is <Scrub value={r} min={2} max={20} label="Radius" show={String} on={setR} />. Besides the centre there are <b>{crossings(r)}</b> crossings.
        </p>
        <p>
          Divide {n} by the odd numbers up to <Scrub value={at} min={1} max={last} step={2} px={5} label="Largest divisor" show={String} on={(v) => setD(v - 1 + (v % 2))} />, drop the fractions, and take the signs in turn:
        </p>
        <p className="sq__terms">
          {terms.slice(0, 7).map((e, i) => `${i ? (i % 2 ? " − " : " + ") : ""}${Math.floor(n / e)}`)}
          {terms.length > 7 && " …"}
        </p>
        <p aria-live="polite">
          Four times this is <b>{shown}</b>
          {shown === crossings(r) ? ", the number of crossings besides the centre." : `, ${Math.abs(shown - crossings(r))} too ${shown > crossings(r) ? "many" : "few"}.`} The area is about {(Math.PI * n).toFixed(1)}.
        </p>
      </div>
    </div>
  );
}
