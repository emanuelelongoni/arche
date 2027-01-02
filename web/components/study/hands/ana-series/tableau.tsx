"use client";

import { useMemo, useState } from "react";
import { Choose, Scrub } from "../kit";
import { about, some } from "../numbers";
import { PAIRS, shapes } from "./orders";
import "./series.css";

const NAMES = ["both like 1, ½, ¼, …", "one absolutely", "neither absolutely"];

/** The table of products, as a square and as a triangle. What is their difference worth? */
export default function Tableau() {
  const [i, setI] = useState(0);
  const [n, setN] = useState(5);
  const pair = PAIRS[i];
  const { square, triangle } = useMemo(() => shapes(pair, n), [pair, n]);
  const rest = square - triangle;
  const w = 440 / (n + 1);
  const cells = Array.from({ length: (n + 1) ** 2 }, (_, j) => [j % (n + 1), Math.floor(j / (n + 1))]);
  return (
    <>
      <p>
        Multiply all terms up to number <Scrub value={n} min={0} max={24} px={14} label="The last number n" on={setN} />. The square is there at once, and the triangle still waits for the dark cells.
      </p>
      <Choose names={NAMES} at={i} on={setI} label="The two sums" />
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label="The products in the square, and those that the triangle does not have yet">
          {cells.map(([x, y]) => {
            const v = pair.a(x) * pair.b(y);
            const side = Math.max(1, Math.sqrt(Math.min(1, Math.abs(v))) * (w - 1.5));
            return <rect key={`${x},${y}`} className={`${x + y <= n ? "cell-in" : "cell-out"}${v < 0 ? " cell-minus" : ""}`} x={10 + (x + 0.5) * w - side / 2} y={10 + (y + 0.5) * w - side / 2} width={side} height={side} />;
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p>
            {i === 0 ? "Here both sums are 1 + ½ + ¼ + ⋯" : i === 1 ? <>One sum is 1 − ½ + ¼ − ⋯, the other 1 − 1/√2 + 1/√3 − ⋯</> : <>Here both sums are 1 − 1/√2 + 1/√3 − ⋯</>}
          </p>
          <p>The square has {about(square, 4)}, the triangle {about(triangle, 4)}.</p>
          <p className="big">{n === 0 ? "There are no dark cells yet." : <>The dark cells are worth {rest > 0 ? some(rest, 4) : about(rest, 4)}.</>}</p>
          <p>{i === 0 ? "If n is large, there are many dark cells, but together they are worth almost nothing." : i === 1 ? "Not at every step, but in the long run they lose their worth, and the triangle comes to the same number as the square." : "However large n is, their worth does not go to 0. The square settles down, and the triangle never does."}</p>
        </div>
      </div>
      <p className="cap">The larger the product, the larger the cell. Very small cells are drawn larger than they are. Hollow cells are negative and count with a minus.</p>
    </>
  );
}
