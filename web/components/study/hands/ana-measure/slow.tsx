"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { late, round, type Kind } from "./late";
import "./slow.css";

const KINDS: { kind: Kind; name: string }[] = [
  { kind: "powers", name: "the powers" },
  { kind: "tower", name: "a tower over (0, 1/n)" },
  { kind: "away", name: "a block over [n, n + 1]" },
  { kind: "round", name: "a block that goes round" },
];
const [W, BASE, H] = [720, 190, 150];

/** Four sequences of functions, and the set of the points that are not yet good at the time N. */
export default function Slow() {
  const [at, setAt] = useState(0);
  const [N, setN] = useState(5);
  const { kind } = KINDS[at];
  const [l, r] = late(kind, N);
  const wide = kind === "away" ? 34 : 1; // how much of the line is drawn
  const X = (x: number) => 20 + (Math.min(x, wide) / wide) * (W - 40);
  const [from, to] = kind === "round" ? round(N) : kind === "away" ? [N, N + 1] : [0, 1 / N];
  const graph =
    kind === "powers"
      ? `M${Array.from({ length: 121 }, (_, i) => `${X(i / 120).toFixed(1)} ${(BASE - (i / 120) ** N * H).toFixed(1)}`).join("L")}`
      : `M${X(0)} ${BASE}H${X(from).toFixed(1)}V${BASE - H}H${X(to).toFixed(1)}V${BASE}H${X(wide)}`;
  return (
    <>
      <p>
        The accuracy is ¹⁄₁₀. At the time <Scrub value={N} min={1} max={32} label="The time N" on={setN} /> the points over the orange strip are not yet good: now or later the error there is larger than ¹⁄₁₀.
      </p>
      <Choose names={KINDS.map((k) => k.name)} at={at} on={setAt} label="The functions" />
      <svg viewBox={`0 0 ${W} 250`} className="art" role="img" aria-label={`The function number ${N}, and the points that are not yet good`}>
        <rect className="slow" x={X(l)} y={BASE - H} width={Math.max(1.5, X(r) - X(l))} height={H} opacity={0.35} />
        <rect className="slow--edge" x={X(l)} y={BASE + 6} width={Math.max(1.5, X(r) - X(l))} height={9} />
        <path className="axis" d={`M${X(0)} ${BASE}H${X(wide)}`} />
        <path className="fn" d={graph} />
        <text x={X(0)} y={BASE + 44} data-start="">
          0
        </text>
        <text x={X(wide) - (kind === "away" ? 60 : 4)} y={BASE + 44}>
          {kind === "away" ? "and so on" : "1"}
        </text>
        {kind === "tower" && (
          <text x={X(to) + 14} y={BASE - H + 16} data-start="">
            height {N}
          </text>
        )}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em", "--say-narrow": "11em" } as React.CSSProperties}>
        <p className="big">{kind === "away" ? "The late points have infinite length." : `The late points have the length ${dec(r - l, 3)}.`}</p>
        <p>
          {kind === "powers"
            ? "The strip gets as short as one likes, but it is never empty. Give it away, and the time N is early enough for all points that remain, for this accuracy."
            : kind === "tower"
              ? "However high the tower is, only the short strip under it is late. So after giving away a little the functions tend to 0 uniformly. Their areas are 1 all the time, and they have nothing to say here."
              : kind === "away"
                ? "Each single point is good from some time on. But at every time an endless piece of the line is still late, because the whole line has no finite length. No small set can be given away that would help."
                : "The strip does not get shorter. The block comes back to every point again and again, so no point is ever good for all later times. The theorem says nothing here, for the values have no limit."}
        </p>
      </div>
    </>
  );
}
