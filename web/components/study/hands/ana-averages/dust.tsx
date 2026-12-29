"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { GRAINS, pieces, share } from "./mass";

/** A magnifying glass on a grain of dust. How much of what one sees is dust? */
export default function Dust() {
  const [which, setWhich] = useState(0);
  const [k, setK] = useState(1);
  const [x, r] = [GRAINS[which], 2 ** -k];
  const part = share(x, r);
  const bars = (a: number, b: number) => {
    const X = (t: number) => 10 + (450 * (t - a)) / (b - a);
    return pieces(a, b, (b - a) / 450)
      .map(([u, v]) => [Math.max(10, X(u)), Math.min(460, X(v))])
      .filter(([u, v]) => v >= u)
      .map(([u, v]) => ({ u, w: Math.max(v - u, 0.8) }));
  };
  const [from, to] = [10 + 450 * Math.max(0, x - r), 10 + 450 * Math.min(1, x + r)];
  return (
    <>
      <Choose names={["a grain inside", "a grain at the edge of a gap"]} at={which} on={setWhich} label="Where you stand" />
      <div className="duo">
        <svg viewBox="0 0 470 250" className="art" role="img" aria-label={`The dust near the grain, ${2 ** (k - 1)} times as large. ${(100 * part).toFixed(1)} percent of the picture is dust.`}>
          {bars(0, 1).map((b, i) => (
            <rect key={i} className="rl-dot" x={round(b.u)} y={14} width={round(b.w)} height={18} />
          ))}
          <path className="rl-thin" d={`M${round(from)} 38L10 98M${round(to)} 38L460 98`} />
          <path className="rl-b" d={`M${round(from)} 38H${round(Math.max(to, from + 1.5))}`} />
          <rect className="rl-wash" x={10} y={98} width={450} height={110} />
          {bars(x - r, x + r).map((b, i) => (
            <rect key={i} className="rl-dot" x={round(b.u)} y={98} width={round(b.w)} height={110} />
          ))}
          <path className="rl-b" d="M235 90V216" />
          <text x={235} y={238} textAnchor="middle">
            you
          </text>
        </svg>
        <Said tall="9em">
          <p>
            The glass makes everything <Scrub value={k} min={1} max={16} label="The strength of the glass" show={(v) => 2 ** (v - 1)} on={setK} /> times as large.
          </p>
          <p className="big">{(100 * part).toFixed(part > 0.999 ? 3 : 1)} percent of what you see is dust.</p>
          <p>{k === 1 ? "Make the glass stronger." : which ? "One half of the picture is the gap. The other half fills up." : k > 9 ? "The gaps are still there. They are too thin to see." : "Make the glass stronger."}</p>
        </Said>
      </div>
      <p className="lab">Above lies the whole stick, below what the glass shows of it. The dust is dark.</p>
    </>
  );
}
