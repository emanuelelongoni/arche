"use client";

import { useMemo, useState } from "react";
import { Scrub } from "../kit";
import { atMost } from "../at-most";
import { about, dec } from "../numbers";
import { block } from "./books";
import "./series.css";

const [L, B, W, N] = [40, 320, 88, 10];

/** The blocks of 1/n^s. Block k lies between q^k/2^s and q^k, with q = 2^(1-s). The reader moves the exponent over the border. */
export default function Blocks() {
  const [tenths, set] = useState(12);
  const s = tenths / 10;
  const q = 2 ** (1 - s);
  const sizes = useMemo(() => Array.from({ length: N }, (_, k) => block(s, k)), [s]);
  const top = Math.max(1, q ** (N - 1));
  const H = 270 / top;
  const sum = sizes.reduce((a, b) => a + b, 0);
  return (
    <>
      <p>
        Take the terms 1/<i>n</i><sup><i>s</i></sup> with <i>s</i> = <Scrub value={tenths} min={5} max={20} px={20} label="The exponent s, in tenths" show={(v) => dec(v / 10, 1)} on={set} />. Each column is a whole block.
      </p>
      <svg viewBox="0 0 960 370" className="art" role="img" aria-label="The first ten blocks">
        <path className="axis" d={`M${L} ${B}H${L + N * W}`} />
        {sizes.map((v, k) => (
          <g key={k}>
            <rect className="column" x={L + k * W + 12} width={W - 24} y={B - v * H} height={v * H} />
            <path className="bound" d={`M${L + k * W + 6} ${B - q ** k * H}h${W - 12}M${L + k * W + 6} ${B - 2 ** -s * q ** k * H}h${W - 12}`} />
            <text x={L + (k + 0.5) * W} y={B + 32} textAnchor="middle">{2 ** k}</text>
          </g>
        ))}
      </svg>
      <p className="cap">Below each column stands the number of terms in the block. The dark lines are what the first term and the next block’s first term give as bounds.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8.5em" } as React.CSSProperties}>
        <p>From block to block the bounds are multiplied by 2<sup>1−<i>s</i></sup>, that is, by {about(q, 3)}.</p>
        <p className="big">{s > 1 ? `The sum has a value, at most ${atMost(1 / (1 - q), 2)}.` : "The sum passes every bound."}</p>
        <p>
          {s > 1
            ? `The first ten blocks give ${about(sum, 3)}. ${s < 1.3 ? "The columns fall so slowly that nobody would guess it from them." : "The columns fall quickly."}`
            : s === 1
              ? "Here the bounds do not change at all, and every block is worth at least one half."
              : "The bounds grow beyond every bound, although the single terms go to 0."}
        </p>
      </div>
    </>
  );
}
