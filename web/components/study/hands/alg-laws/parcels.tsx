"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { pack } from "./tables";
import "../alg-shared/small.css";

const N = 6;
const at = (x: number, y: number) => [36 + x * 44, 236 - y * 40];

/** The reader says where l(z) and r(z), or three such elements, shall go, and the tool says where to send z. */
export default function Parcels() {
  const [three, setThree] = useState(0);
  const [t, setT] = useState([2, 1, 3]);
  const [a, b, c] = t;
  const n = (i: number) => <Scrub value={t[i]} min={0} max={N - 1} label={`Demand ${i + 1}`} on={(v) => setT(t.map((o, j) => (i === j ? v : o)))} />;
  const inner = three ? pack(b, c) : b;
  const z = pack(a, inner);
  const shown = three ? [b, c] : [a, b];
  const path = [];
  for (let s = 0; s < 2 * N - 1; s++) for (let y = 0; y <= s; y++) if (s - y < N && y < N && s < N) path.push(at(s - y, y));
  return (
    <>
      <p>Let the algebra be 0, 1, 2, …, with the parcels of the grid. Where shall the elements go?</p>
      <Choose names={["two demands", "three demands"]} at={three} on={setThree} label="How many demands" />
      <p style={{ fontSize: "1.1em" }}>
        {three ? (
          <>
            l(z) ↦ {n(0)}, l(r(z)) ↦ {n(1)}, r(r(z)) ↦ {n(2)}
          </>
        ) : (
          <>
            l(z) ↦ {n(0)}, r(z) ↦ {n(1)}
          </>
        )}
      </p>
      <div className="duo duo--even">
        <svg viewBox="0 0 280 262" className="art art--square" role="img" aria-label={`The parcel of ${shown.join(" and ")} is ${pack(shown[0], shown[1])}`} style={{ maxWidth: 380, margin: "0 auto" }}>
          <path className="guide" d={`M${path.map((p) => p.join(" ")).join("L")}`} />
          {[...Array(N).keys()].map((x) =>
            [...Array(N).keys()].map((y) => {
              const me = x === shown[0] && y === shown[1];
              return (
                <g key={`${x},${y}`} transform={`translate(${at(x, y).join(" ")})`}>
                  <circle r={me ? 17 : 13} fill={me ? "var(--canopy)" : "var(--air-2)"} />
                  <text dominantBaseline="central" style={{ fontSize: 14, fill: me ? "#fff" : "var(--ink-3)", fontWeight: me ? 600 : 400 }}>
                    {pack(x, y)}
                  </text>
                </g>
              );
            }),
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">Send z to {z}.</p>
          <p>
            {three ? `First pack ${b} and ${c}. This is ${inner}, and r(z) must go there. Then pack ${a} and ${inner}. This is ${z}.` : `The parcel of ${a} and ${b} has the number ${z}. Unpack it, and l gives ${a} and r gives ${b}.`}
          </p>
          <p>{three ? "Three demands, and one element was enough to satisfy them." : a === b ? "Both may go to the same number, too." : "Two demands that have nothing to do with each other, and one element satisfies both."} No other value of z will do.</p>
        </div>
      </div>
    </>
  );
}
