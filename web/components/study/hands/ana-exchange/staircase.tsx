"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { about, clamp, dec, some } from "../numbers";
import { lasts, rest, takes } from "./tables";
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
  return (
    <>
      <p>
        Now take a coin that shows heads with the chance <Scrub value={tenth} min={2} max={9} px={22} label="The chance of heads, in tenths" show={(v) => dec(v / 10, 1)} on={setH} />, the same at every throw, whatever came before. The whole area of the endless staircase is what you pay on average, in euros.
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
      <p className="cap">Only the first {N} {way === 0 ? "rows" : "columns"} are drawn{way === 0 ? "" : ", with the pieces of all rows in them"}. All the later ones belong to the area as well.</p>
      <p>
        Look at {way === 0 ? "row" : "column"} <Scrub value={i} min={1} max={N} px={22} label="The number of the row or column" on={(v) => setI(clamp(v, 1, N))} />.
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p>
          {way === 0
            ? `The game ends with throw ${i} with a chance of ${some(lasts(h, i), 4)}${i === 1 ? "" : `, for then the ${i === 2 ? "throw" : `${i - 1} throws`} before it ${i === 2 ? "shows" : "show"} tails and this one heads`}, and then you pay ${i} ${i === 1 ? "euro" : "euros"}. So the strip is ${i} wide, and its area is ${some(i * lasts(h, i), 4)}.`
            : `Throw ${i} takes place with a chance of ${some(takes(h, i), 4)}, ${i === 1 ? "" : `for this the ${i === 2 ? "throw" : `${i - 1} throws`} before it must show tails, `}and it costs one euro. So the strip is 1 wide, and its area is ${some(takes(h, i), 4)}.`}
        </p>
        <p className="big">All together you pay {about(1 / h, 2)} euros on average.</p>
        <p>
          The strips after number {i} add another {some(rest(h, i, way === 0), 4)} euros. {way === 0 ? "Here a term has two factors, and the sum is not easy to see." : `Each column is ${dec(1 - h, 1)} times the one before, and such a sum is known: 1 divided by ${dec(h, 1)}.`}
        </p>
      </div>
    </>
  );
}
