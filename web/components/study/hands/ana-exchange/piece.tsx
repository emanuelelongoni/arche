"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import { entry, piece } from "./tables";
import "./exchange.css";

const [N, L, C] = [9, 20, 47];
const all = Array.from({ length: N }, (_, i) => i + 1);
/** A number of the form a/2^e. */
const Bin = ({ v }: { v: number }) => {
  let d = 1;
  while ((v * d) % 1) d *= 2;
  return d === 1 ? <>{v}</> : <span className="fr"><sup>{v * d}</sup>⁄<sub>{d}</sub></span>;
};

/** The reader cuts a finite piece out of the endless table. With `show=less` the sizes in the later rows are smaller and smaller. */
export default function Piece({ show = "coins" }: { show?: "coins" | "less" }) {
  const less = show === "less";
  const [[m, n], set] = useState([3, less ? 5 : 3]);
  const svg = useRef<SVGSVGElement>(null);
  const put = (r: number, c: number) => set([clamp(Math.round(r), 1, N), clamp(Math.round(c), 1, N)]);
  const { worth, sizes } = piece(m, n, less);
  return (
    <>
      <p>{less ? "Here row 1 holds a coin of +1/2 and a debt of −1/2, row 2 holds +1/4 and −1/4, and so on, always half as much. (The smallest circles are drawn larger than they should be.)" : "Pull the corner of the piece, higher and wider."}{less && " Pull the corner again."}</p>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label={`The first ${m} rows and ${n} columns of the table`}>
          <rect className="cut-out" x={L} y={L} width={n * C} height={m * C} />
          {all.flatMap((j) =>
            all.map((k) => {
              const v = entry(j, k, less);
              const [x, y] = [L + (k - 0.5) * C, L + (j - 0.5) * C];
              return (
                <g key={`${j},${k}`}>
                  <circle className="spot" cx={x} cy={y} r={1.5} />
                  {v !== 0 && <circle className={v > 0 ? "coin" : "debt"} cx={x} cy={y} r={less ? Math.max(2.5, 17 * Math.SQRT2 * Math.sqrt(Math.abs(v))) : 14} />}
                </g>
              );
            }),
          )}
          <Grip svg={svg} x={L + n * C} y={L + m * C} now={m} min={1} max={N} says={`${m} rows and ${n} columns`} kind="b" label="The corner of the piece" move={(x, y) => put((y - L) / C, (x - L) / C)} nudge={(d, up) => (up ? put(m - d, n) : put(m, n + d))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p>
            {m} {m === 1 ? "row" : "rows"}, {n} {n === 1 ? "column" : "columns"}.
          </p>
          <p className="big">
            The piece is worth <Bin v={worth} />.
          </p>
          {less ? (
            <>
              <p>
                The sizes in it add up to <Bin v={sizes} />. Row 1 has sizes of 1 in all, row 2 of 1/2, and so on. All sizes together are worth 2, so outside of the piece there remains <Bin v={2 - sizes} />.
              </p>
              <p>If you only add new places, in whatever order, your result will never move by more than that. In every row the coin and its debt cancel, and the sizes have a finite sum. So whoever lets every place have its turn exactly once ends at the same number as by rows. So the total is 0 for everybody.</p>
            </>
          ) : (
            <>
              <p>{m >= n ? `It is at least as high as wide. The debt of row ${n} lies just outside, to the right.` : `It is wider than high. Every coin in it has its debt beside it.`}</p>
              <p>{m >= n ? "Make it higher, and nothing changes. That is what your brother does." : "Make it wider, and nothing changes. That is what your sister does."} Inside there are {sizes === 1 ? "one coin and no debt" : `${sizes} coins and debts together`}, and outside endlessly many.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
