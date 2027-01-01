"use client";

import { useState } from "react";
import { comers, FIRST, places, SHOWN, to } from "./giving-way";
import "./size.css";

const TOP = 46;
const LOW = 196;
const at = (n: number) => 66 + 74 * n;

/** The first attempt at a bijection, with its clash. The reader lets one number after another use the other map, and the clash moves on. */
export default function Repairs() {
  const [uses, set] = useState(FIRST);
  const who = places.map((y) => comers(uses, y));
  const clash = who.findIndex((c) => c.length > 1);
  const alone = who.findIndex((c) => c.length === 0);
  const turn = (x: number) => x > 0 && set(uses.map((u, i) => (i === x ? !u : u)));
  const line = (x: number, y: number) => {
    const [u, v] = [at(y) - at(x), LOW - TOP];
    const l = Math.hypot(u, v);
    return `M${at(x) + (20 * u) / l} ${TOP + (20 * v) / l}L${at(y) - (20 * u) / l} ${LOW - (20 * v) / l}`;
  };
  const edge = clash === SHOWN - 1;
  return (
    <>
      <svg viewBox="0 0 640 240" className="art repairs" role="group" aria-label="Above the numbers of X, below those of Y, and a line from each number to its partner">
        <text x={16} y={TOP + 7} className="repairs__set">
          X
        </text>
        <text x={16} y={LOW + 7} className="repairs__set">
          Y
        </text>
        {places.map((x) => (
          <path key={x} className="repairs__line" data-uses={uses[x] || undefined} d={line(x, to(uses, x))} />
        ))}
        <path className="repairs__line repairs__line--out" d={line(SHOWN, SHOWN - 1)} />
        {places.map((x) => (
          <g
            key={x}
            className="repairs__node"
            data-uses={uses[x] || undefined}
            role="button"
            tabIndex={x ? 0 : -1}
            aria-disabled={x === 0 || undefined}
            aria-pressed={uses[x]}
            aria-label={`${x} uses f`}
            onClick={() => turn(x)}
            onKeyDown={(e) => {
              if (e.key !== "Enter" && e.key !== " ") return;
              e.preventDefault();
              turn(x);
            }}
          >
            <rect x={at(x) - 36} y={TOP - 42} width={72} height={84} />
            <circle cx={at(x)} cy={TOP} r={20} />
            <text x={at(x)} y={TOP + 8}>
              {x}
            </text>
          </g>
        ))}
        {places.map((y) => (
          <g key={y} className="repairs__goal" data-many={who[y].length > 1 || undefined} data-none={who[y].length === 0 || undefined}>
            <circle cx={at(y)} cy={LOW} r={20} />
            <text x={at(y)} y={LOW + 8}>
              {y}
            </text>
          </g>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.4em" } as React.CSSProperties}>
        <p className="big">{edge && alone < 0 ? "The clash has reached the edge." : clash >= 0 ? `Two numbers go to ${clash}.` : `Nobody goes to ${alone}.`}</p>
        <p>
          {edge && alone < 0
            ? `All is well in front of it. But ${SHOWN}, which is not drawn, goes back to ${SHOWN - 1} too. With a longer picture you would only move on.`
            : clash >= 0
              ? `They are ${who[clash][0]} and ${who[clash][1]}. ${who[clash][0] === 0 ? "The number 0 has no other choice. " : ""}${alone >= 0 ? `And nobody goes to ${alone}.` : `Can ${who[clash][1]} give way?`}`
              : "Each number of Y needs somebody who goes there."}
        </p>
      </div>
      {uses !== FIRST && (
        <div className="hands__acts">
          <button type="button" className="drill__link" onClick={() => set(FIRST)}>
            Begin again
          </button>
        </div>
      )}
    </>
  );
}
