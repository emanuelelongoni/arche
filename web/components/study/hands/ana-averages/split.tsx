"use client";

import { useState } from "react";
import { Choose, Frac, Scrub } from "../kit";
import { Said } from "../ana-shared/plot";

const FIRST: [number, number][] = [[4, 2], [3, 3], [5, 0], [2, 6], [0, 4], [6, 1]];

/** Two masses at each of six places. Which part belongs to the second, and what has a density? */
export default function Split() {
  const [all, setAll] = useState(FIRST);
  const [at, setAt] = useState(4);
  const [m, v] = all[at];
  const put = (i: 0 | 1) => (w: number) => setAll(all.map((p, j) => (j === at ? ((i ? [p[0], w] : [w, p[1]]) as [number, number]) : p)));
  const alone = all.filter((p) => !p[0]).reduce((s, p) => s + p[1], 0);
  const total = all.reduce((s, p) => s + p[1], 0);
  const Y = (h: number) => 176 - 18 * h;
  return (
    <>
      <Choose names={all.map((_, i) => `place ${i + 1}`)} at={at} on={setAt} label="The place" />
      <div className="duo">
        <svg viewBox="0 0 470 262" className="art" role="img" aria-label={`The masses of mu and nu: ${all.map((p, i) => `at place ${i + 1} ${p[0]} and ${p[1]}`).join(", ")}`}>
          <path className="axis" d="M60 176H464" />
          {all.map(([a, b], i) => {
            const x = 72 + 66 * i;
            return (
              <g key={i}>
                <rect className="rl-wash" x={x} y={Y(a)} width={22} height={18 * a} />
                <rect className="rl-dot" x={x + 24} y={Y(b)} width={22} height={18 * b} />
                {i === at && <path className="rl-b" d={`M${x} 181H${x + 46}`} />}
                {[a + b ? [b, a + b] : null, a ? [b, a] : null].map((q, j) => (
                  <foreignObject key={j} x={x - 6} y={190 + 36 * j} width={58} height={32}>
                    <div style={{ textAlign: "center" }}>{q ? <Frac n={q[0]} d={q[1]} /> : "none"}</div>
                  </foreignObject>
                ))}
              </g>
            );
          })}
          <text x={36} y={210} textAnchor="middle">
            u
          </text>
          <text x={36} y={246} textAnchor="middle">
            h
          </text>
        </svg>
        <Said tall="13em">
          <p>
            At place {at + 1} the mass of μ is <Scrub value={m} min={0} max={9} label="The mass of mu" on={put(0)} />, and the mass of ν is <Scrub value={v} min={0} max={9} label="The mass of nu" on={put(1)} />.
          </p>
          <p className="big">{m ? "Here ν has the density h = ν/μ." : v ? "Here only ν has mass, so u = 1. No density can give it." : "Here is nothing at all."}</p>
          <p>{alone ? `Of the ${total} units of ν, ${total - alone} have a density and ${alone} ${alone === 1 ? "sits" : "sit"} where μ has nothing.` : `All ${total} units of ν have a density for μ.`}</p>
        </Said>
      </div>
      <p className="lab">The light column is μ, the dark one is ν. The number u is the part of ν in both together, and h = u/(1 − u).</p>
    </>
  );
}
