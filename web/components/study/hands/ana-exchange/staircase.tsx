"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { lasts, takes } from "./tables";
import "./exchange.css";

const [L, B, W, H, N] = [50, 330, 72, 300, 12];

/** One staircase, cut into lying strips or into standing ones. The reader changes the coin. */
export default function Staircase() {
  const [tenth, setH] = useState(5);
  const [way, setWay] = useState(0);
  const [i, setI] = useState(2);
  const h = tenth / 10;
  const steps = Array.from({ length: N }, (_, k) => k + 1);
  const Y = (v: number) => B - v * H;
  const sum = steps.slice(0, i).reduce((s, k) => s + (way === 0 ? k * lasts(h, k) : takes(h, k)), 0);
  return (
    <>
      <p>
        Now take a coin that shows heads with the chance <Scrub value={tenth} min={2} max={9} px={22} label="The chance of heads, in tenths" show={(v) => dec(v / 10, 1)} on={setH} />. The whole area is what you pay on average.
      </p>
      <Choose names={["cut into rows", "cut into columns"]} at={way} on={setWay} label="How to cut" />
      <svg viewBox="0 0 960 380" className="art" role="img" aria-label={way === 0 ? "The staircase, cut into rows" : "The staircase, cut into columns"}>
        {steps.map((k) =>
          way === 0 ? (
            <rect key={k} className={k === i ? "strip strip-now" : "strip"} x={L} y={Y(takes(h, k))} width={k * W} height={lasts(h, k) * H} />
          ) : (
            <rect key={k} className={k === i ? "strip strip-now" : "strip"} x={L + (k - 1) * W} y={Y(takes(h, k))} width={W} height={takes(h, k) * H} />
          ),
        )}
        <path className="axis" d={`M${L} ${B}H${L + N * W}M${L} ${B}V20`} />
        {steps.map((k) => (
          <text key={k} x={L + (k - 0.5) * W} y={B + 30} textAnchor="middle">{k}</text>
        ))}
      </svg>
      <p className="cap">The strips after number {N} are not drawn. They belong to the area as well.</p>
      <p>
        Look at {way === 0 ? "row" : "column"} <Scrub value={i} min={1} max={N} px={22} label="The number of the row or column" on={(v) => setI(clamp(v, 1, N))} />.
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p>
          {way === 0
            ? `The game ends with throw ${i} with the chance ${dec(lasts(h, i), 4)}, and then you pay ${i} ${i === 1 ? "euro" : "euros"}. So the strip is ${i} wide, and its area is ${dec(i * lasts(h, i), 4)}.`
            : `Throw ${i} takes place with the chance ${dec(takes(h, i), 4)}, and it costs one euro. So the strip is 1 wide, and its area is ${dec(takes(h, i), 4)}.`}
        </p>
        <p className="big">Together you pay {dec(1 / h, 2)} euros on average.</p>
        <p>
          The first {i === 1 ? "strip gives" : `${i} strips give`} {dec(sum, 3)} of it. {way === 0 ? "Here a term has two factors, and the sum is not easy to see." : `Each column is ${dec(1 - h, 1)} times the one before, and such a sum is known: 1 divided by ${dec(h, 1)}.`}
        </p>
      </div>
    </>
  );
}
