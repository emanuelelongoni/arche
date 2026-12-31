"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Said, round } from "../ana-shared/plot";
import { dec } from "../numbers";
import { late } from "./near";

const N = 7;
const Y = (v: number) => 180 - 38 * Math.min(4.2, Math.max(-4, Math.log10(v)));
/** The large number for a place of the slider, rounded. We calculate with the rounded number. */
const large = (at: number) => { const v = 10 ** (at / 8); return v < 10 ? Math.round(10 * v) / 10 : Math.round(v); };

/** The terms k!/λ^k. Each of them except the constant one begins only when it has become small. */
export default function Late() {
  const [at, setAt] = useState(8);
  const lam = large(at);
  const terms = late(lam, N);
  const on = terms.filter((t) => t.on > 0).length;
  const plain = terms.reduce((s, t) => s + t.term, 0);
  const soft = terms.reduce((s, t) => s + t.term * t.on, 0);
  return (
    <>
      <p>
        The coefficients are 1, 1, 2, 6, 24, 120, 720, …, and <i>λ</i> = <Scrub value={at} min={1} max={42} px={10} label="The large number, in eighths of a power of ten" show={(v) => (large(v) < 10 ? dec(large(v), 1) : large(v).toLocaleString("en-US"))} on={setAt} />.
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 360" className="art art--square" role="img" aria-label={`The sizes of the first ${N} terms. ${on} of them have begun.`}>
          <path className="axis" d={`M20 ${Y(1)}H440`} />
          {terms.map((t, k) => {
            const [x, y] = [42 + 58 * k, round(Y(t.term))];
            const box = { x: x - 18, y: Math.min(y, Y(1)) - 1, width: 36, height: Math.abs(y - Y(1)) + 2 };
            return (
              <g key={k}>
                <rect {...box} style={{ fill: "none", stroke: "var(--rl-a, currentColor)", strokeWidth: 1.2, strokeDasharray: t.on ? undefined : "4 4" }} />
                {t.on > 0 && <rect {...box} className="rl-wash" style={{ opacity: t.on }} />}
                <circle className={t.on > 0 ? "rl-dot" : "rl-dash"} cx={x} cy={y} r="6" />
              </g>
            );
          })}
        </svg>
        <Said tall="15em">
          <p className="big">
            {on === 1 ? "Only the first term has begun." : `${on} of these ${N} terms have begun.`}
          </p>
          <p>
            Each dot shows the size of a term. On the line it is 1, above it larger, below it smaller, by equal steps for equal factors. All terms below 0.0001 stand on the lowest level. Dashed terms have not begun.
          </p>
          <p>
            The {N} terms add up to {dec(plain, 4)}. What has begun gives {dec(soft, 4)}. Both are rounded.
          </p>
          <p>{on < N ? `The next one begins just after λ = ${terms[on].from.toLocaleString("en-US")}. How large is the whole term there, before the switch makes it smaller?` : "Each of them, except the constant first one, was small when it began."}</p>
        </Said>
      </div>
    </>
  );
}
