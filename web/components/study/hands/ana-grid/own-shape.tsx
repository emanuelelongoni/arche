"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Size } from "./size";
import { errors, grid, SHAPES, sum } from "./waves";

const X = (x: number) => 20 + (x * 520) / (2 * Math.PI);
const PLACES = Array.from({ length: 391 }, (_, i) => (i * 2 * Math.PI) / 390);
const [TOP, LOW] = [175, 330];
const SAY = ["", "", "Here straight lines from point to point do about as well.", "Near the jump the error does not go away, however many points one takes: between two points the function has already jumped, and nobody has seen where."];

/** The reader's own function and grid: the sum of waves through its values, the shares of the waves, and the error beside that of straight lines. */
export default function OwnShape() {
  const [at, setAt] = useState(1);
  const [N, setN] = useState(9);
  const { f } = SHAPES[at];
  const { waves, lines, g } = errors(f, N);
  const y = (v: number) => (TOP - v * 48).toFixed(1);
  const size = g.map(({ re, im }) => Math.hypot(re, im));
  const digits = (v: number) => Math.max(0, 16 + Math.log10(Math.max(v, 1e-16)));
  const wide = Math.min(26, 500 / g.length);
  return (
    <>
      <Choose names={SHAPES.map((s) => s.name)} at={at} on={setAt} label="The function" />
      <p>
        It is known at <Scrub value={N} min={3} max={49} step={2} px={10} label="Number of points" on={(v) => setN(2 * Math.floor(v / 2) + 1)} /> points.
      </p>
      <div className="duo">
        <svg viewBox="0 0 560 345" className="art" role="img" aria-label="The function, the sum of waves through the points, and below the shares of the waves">
          <path className="axis" d={`M10 ${TOP}H550`} />
          <path className="goal" d={`M${PLACES.map((x) => `${X(x).toFixed(1)} ${y(f(x === 2 * Math.PI ? 0 : x))}`).join("L")}`} style={{ opacity: 0.55 }} />
          <path className="hop hop-b" d={`M${PLACES.map((x) => `${X(x).toFixed(1)} ${y(sum(g, x))}`).join("L")}`} style={{ strokeWidth: 2.4 }} />
          {[...grid(f, N), f(0)].map((v, l) => (
            <circle key={l} cx={X((2 * Math.PI * l) / N).toFixed(1)} cy={y(v)} r={4.5} className="dot-a" />
          ))}
          <path className="axis" d={`M10 ${LOW}H550`} />
          {size.map((v, j) => (
            <rect key={j} x={(20 + (j * 520) / g.length).toFixed(1)} width={(wide * 0.7).toFixed(1)} y={(LOW - digits(v) * 7).toFixed(1)} height={(digits(v) * 7).toFixed(1)} style={{ fill: "var(--canopy)" }} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">
            {waves < 1e-12 ? (
              "Exact, as far as the machine can tell."
            ) : (
              <>
                With waves the error is <Size v={waves} />.
              </>
            )}
          </p>
          <p>
            With straight lines from point to point it is <Size v={lines} />.
          </p>
          <p>{at > 1 ? SAY[at] : waves < 1e-12 ? "More points only add rounding." : waves > lines ? "With so few points the waves are not better yet. Take some more." : "Every few points more give the waves another digit. The lines become only about four times as good with twice as many points."}</p>
        </div>
      </div>
      <p className="lab">Below: the share of each wave, from slow to fast. One digit more or less is one step in height, so a straight slope is a geometric sequence.</p>
    </>
  );
}
