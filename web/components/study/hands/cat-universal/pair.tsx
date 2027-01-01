"use client";

import { useState, type CSSProperties } from "react";
import { Choose, signed } from "../kit";
import { upTo } from "../set-numbers/counting";
import { GROUPS, at, mul, power } from "./best";
import "./pair.css";

const R = 3;
/** b and c with small numbers written above them. */
const word = (m: number, n: number) => {
  const one = (x: string, k: number) => k !== 0 && <>{x}{k !== 1 && <sup>{signed(k)}</sup>}</>;
  return m || n ? <>{one("b", m)}{one("c", n)}</> : "e";
};

/** Two elements of a group of the reader's choice, and the only homomorphism from ℤ × ℤ that can carry the first pair to them. */
export default function CopiedPair() {
  const [{ g, b, c }, set] = useState({ g: 0, b: "r", c: "r²" });
  const { all } = GROUPS[g];
  const names = all.map((x) => x.name);
  const [i, j] = [at(all, b), at(all, c)];
  const [bc, cb] = [mul(all, i, j), mul(all, j, i)];
  const ok = bc === cb;
  const to = (m: number, n: number) => mul(all, power(all, i, m), power(all, j, n));
  const one = at(all, "e");
  // The nearest place beside (0, 0) that goes to e: an equation that holds for this pair, and not for the first one.
  const near = upTo((2 * R + 1) ** 2)
    .map((k) => [(k % (2 * R + 1)) - R, Math.floor(k / (2 * R + 1)) - R])
    .filter(([m, n]) => (m || n) && to(m, n) === one)
    .sort((x, y) => Math.abs(x[0]) + Math.abs(x[1]) - Math.abs(y[0]) - Math.abs(y[1]) || y[0] - x[0] || y[1] - x[1])[0];
  return (
    <>
      <p>Choose two elements of a group. Here r turns, s is an exchange or a mirror, and rs means: first s, then r.</p>
      <Choose names={GROUPS.map((x) => x.name)} at={g} on={(k) => set({ g: k, b: "r", c: "r²" })} label="A group" />
      <div className="duo">
        <svg viewBox="0 0 420 420" className="art art--square copies" role="img" aria-label={ok ? "Where each pair of integers goes" : "The pairs of integers"}>
          {upTo((2 * R + 1) ** 2).map((k) => {
            const [m, n] = [(k % (2 * R + 1)) - R, R - Math.floor(k / (2 * R + 1))];
            const v = to(m, n);
            const first = (m === 1 && n === 0) || (m === 0 && n === 1);
            return (
              <g key={k} transform={`translate(${210 + m * 58} ${210 - n * 58})`}>
                <circle r={25} data-first={first || undefined} data-off={!ok || undefined} style={{ "--hue": 90 + (v * 360) / all.length } as CSSProperties} data-one={v === one || undefined} />
                {(ok || first || (!m && !n)) && <text y={6}>{names[v]}</text>}
              </g>
            );
          })}
        </svg>
        <div>
          <p className="lab">b, the image of (1, 0)</p>
          <Choose names={names} at={i} on={(k) => set({ g, b: names[k], c })} label="The element b" />
          <p className="lab">c, the image of (0, 1)</p>
          <Choose names={names} at={j} on={(k) => set({ g, b, c: names[k] })} label="The element c" />
          <div className="duo__say" style={{ "--say": "11em" } as CSSProperties} aria-live="polite">
            <p className="big">{ok ? "They commute, and here is the homomorphism." : "They do not commute, and there is none."}</p>
            <p>
              {ok && (
                <>
                  The place (m, n) goes to b<sup>m</sup>c<sup>n</sup>.
                </>
              )}
              {ok && near && (
                <>
                  {" "}
                  For your pair more is true than it has to be: {word(near[0], near[1])} = e, since ({signed(near[0])}, {signed(near[1])}) goes to e. Of the first pair this is not true.
                </>
              )}
              {!ok &&
                `Here bc = ${names[bc]} and cb = ${names[cb]}. But (1, 0) + (0, 1) and (0, 1) + (1, 0) are the same place, (1, 1), and it cannot go to both.`}
            </p>
          </div>
        </div>
      </div>
    </>
  );
}
