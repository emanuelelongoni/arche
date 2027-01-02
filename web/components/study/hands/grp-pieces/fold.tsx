"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import "./pieces.css";

const at = (t: number, r: number) => [150 + r * Math.cos(2 * Math.PI * t), 150 - r * Math.sin(2 * Math.PI * t)].map((v) => v.toFixed(1));

/** The numbers z with z to the power 2^n equal to 1, and what squaring does with them. */
export default function Fold() {
  const [n, set] = useState(4);
  const [k, move] = useState(3);
  const N = 2 ** n;
  const j = k % N;
  const spots: [number, string][] = [[j / N, "z"], [j / N + 0.5, "−z"], [(2 * j) / N, "z²"]];
  return (
    <div className="duo">
      <svg viewBox="0 0 300 300" className="art art--square lattice" role="img" aria-label={`${N} points on the unit circle. z and −z have the same square`}>
        <circle cx={150} cy={150} r={104} className="lattice__ring" />
        {Array.from({ length: N }, (_, i) => {
          const [x, y] = at(i / N, 104);
          return <circle key={i} cx={x} cy={y} r={n > 5 ? 3 : 5} className={i % 2 ? "lattice__open" : "lattice__line"} />;
        })}
        {spots.map(([t, s]) => {
          const [x, y] = at(t, 104);
          const [u, v] = at(t, s === "z²" ? 76 : 130);
          return (
            <g key={s}>
              <circle cx={x} cy={y} r={9} className="lattice__image" />
              <text x={u} y={Number(v) + 6}>
                {s}
              </text>
            </g>
          );
        })}
      </svg>
      <div>
        <p>
          Take the {N} numbers with z<sup>{N}</sup> = 1, so <i>n</i> = <Scrub value={n} min={1} max={7} label="n" on={set} />. Move z: <Scrub value={j} min={0} max={N - 1} px={N > 32 ? 5 : 12} label="Number of the point z" on={move} />
        </p>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p>z and −z have the same square. So squaring folds the {N} points into the {N / 2} full ones.</p>
          <p>Each full point is a square of two points. Each open one is the square of two points that come in only with <i>n</i> = {n + 1}.</p>
          <p>In the whole group T all <i>n</i> are there at once. Then nothing is missing, and the folded group is T again.</p>
        </div>
      </div>
    </div>
  );
}
