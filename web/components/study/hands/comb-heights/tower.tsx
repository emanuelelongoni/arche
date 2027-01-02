"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import { list } from "../grp-permutations/draw";
import "./heights.css";

const AT = [[80, 240], [320, 240], [320, 50], [80, 50]];
const NAMES = ["first", "second", "third", "fourth"];

/** Four signs around the tower, and the heights to which one is led. */
export default function Tower() {
  const [d, set] = useState([4, 4, 4, 4]);
  const sum = d.reduce((a, b) => a + b, 0);
  const h = d.map((_, i) => d.slice(0, i).reduce((a, b) => a + b, 0));
  const fixed = d.map((x) => x - 4).filter(Boolean);
  return (
    <>
      <p>
        The signs, once around:{" "}
        {d.map((x, i) => (
          <span key={i}>
            <Scrub value={x} min={-40} max={40} px={12} label={`The ${NAMES[i]} sign`} on={(v) => set(d.map((y, j) => (j === i ? v : y)))} />
            {i < 3 ? ", " : ". "}
          </span>
        ))}
        The first corner has the height 0, and each sign gives the next height.
      </p>
      <div className="duo">
        <svg viewBox="0 0 400 290" className="art art--square tower" role="img" aria-label={`Heights of the corners: ${h.join(", ")}, and back at the first ${sum}`}>
          <rect x={120} y={86} width={160} height={118} className="tower__wall" />
          {AT.map(([x, y], i) => {
            const [u, v] = AT[(i + 1) % 4];
            const [e, f] = [Math.sign(u - x), Math.sign(v - y)];
            const [p, q] = [u - 32 * e, v - 32 * f];
            const flat = f === 0;
            return (
              <g key={i}>
                <path className="tower__flight" d={`M${x + 28 * e} ${y + 28 * f}L${p} ${q}M${p - 10 * e - 6 * f} ${q - 10 * f - 6 * e}L${p} ${q}L${p - 10 * e + 6 * f} ${q - 10 * f + 6 * e}`} />
                <text className="tower__sign" x={(x + u) / 2 + (flat ? 0 : i === 1 ? -26 : 26)} y={(y + v) / 2 + (flat ? (i === 0 ? -14 : 28) : 6)}>
                  {d[i] > 0 ? `+${d[i]}` : signed(d[i])}
                </text>
              </g>
            );
          })}
          {AT.map(([x, y], i) => (
            <g key={i} transform={`translate(${x} ${y})`}>
              <circle r={24} className="tower__spot" />
              <text y={7}>{signed(h[i])}</text>
            </g>
          ))}
          {sum !== 0 && (
            <text x={34} y={247} className="tower__bad">
              {signed(sum)}?
            </text>
          )}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{sum ? `Back at the first corner one should be at ${signed(sum)}.` : "It closes."}</p>
          <p>{sum ? "But it is the corner with the height 0. Yet at each corner by itself the two signs fit." : `The heights ${list(h.map(signed))} fit all four signs. So do these heights with any number added to all of them.`}</p>
          <p>
            {fixed.length ? `You have changed ${fixed.length === 1 ? "one sign" : `${fixed.length} signs`}, by ${list(fixed.map(signed))}${fixed.length > 1 ? `, together by ${signed(sum - 16)}` : ""}.` : "These are the signs of the tower."}{" "}
            {sum !== 0 && "Put all that is wrong on one sign:"}
          </p>
          <p className="hands__acts">
            {sum !== 0 && NAMES.map((n, i) => <button key={n} type="button" className="btn" onClick={() => set(d.map((x, j) => (j === i ? x - sum : x)))}>{n}</button>)}
            {fixed.length > 0 && <button type="button" className="btn" onClick={() => set([4, 4, 4, 4])}>Four again on each</button>}
          </p>
        </div>
      </div>
    </>
  );
}
