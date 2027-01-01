"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { made, type Motion } from "./motions";
import "./portrait.css";

const FROM: [string, number, number, number][] = [
  ["Neighbours", 5, 0, 1],
  ["In the hexagon", 6, 0, 2],
  ["At a right angle", 6, 0, 3],
  ["Twelve", 12, 1, 6],
];
const gcd = (a: number, b: number): number => (b ? gcd(b, a % b) : a);

/** Two mirrors of a regular polygon, and everything they make of one flag. */
export default function TwoMirrors() {
  const [[n, i, j], set] = useState<[number, number, number]>([5, 0, 1]);
  const list = made([[-1, i], [-1, j]], n);
  const steps = (j - i + n) % n;
  const turn = n / gcd(n, steps);
  const at = (r: number, a: number) => `${(150 + r * Math.sin(a)).toFixed(2)} ${(150 - r * Math.cos(a)).toFixed(2)}`;
  const flag = ([e, b]: Motion) => {
    const go = (a: number) => e * a + (2 * Math.PI * b) / n;
    const [u, w] = [((i + 0.14) * Math.PI) / n, ((i + 0.72) * Math.PI) / n];
    return `M${at(42, go(u))}L${at(112, go(u))}L${at(92, go(w))}L${at(82, go(u))}`;
  };
  const line = (k: number) => `M${at(146, (k * Math.PI) / n)}L${at(-146, (k * Math.PI) / n)}`;
  return (
    <>
      <Choose names={FROM.map((f) => f[0])} at={FROM.findIndex((f) => f[1] === n && f[2] === i && f[3] === j)} on={(k) => set([FROM[k][1], FROM[k][2], FROM[k][3]])} label="Begin with" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square portrait" role="img" aria-label={`A regular polygon with ${n} corners, ${i === j ? "one mirror chosen twice" : "two of its mirrors"}, and ${list.length} images of one flag`}>
          <path d={`M${Array.from({ length: n }, (_, k) => at(126, (2 * Math.PI * k) / n)).join("L")}Z`} className="side" />
          <path d={line(i)} className="glass" />
          <path d={line(j)} className="glass glass--two" />
          {list.map((g, k) => (
            <path key={g.join()} d={flag(g)} className={`flag${k ? "" : " flag--first"}${g[0] < 0 ? " flag--over" : ""}`} />
          ))}
        </svg>
        <div>
          <p>
            A regular polygon with <Scrub value={n} min={3} max={12} label="Number of corners" on={(v) => set([v, Math.min(i, v - 1), Math.min(j, v - 1)])} /> corners has {n} mirrors. Take the mirrors number <Scrub value={i} min={0} max={n - 1} label="First mirror" on={(v) => set([n, v, j])} /> and <Scrub value={j} min={0} max={n - 1} label="Second mirror" on={(v) => set([n, i, v])} />.
          </p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
            {i === j ? (
              <p>This is one mirror taken twice. It makes two motions, itself and the identity.</p>
            ) : (
              <>
                <p>
                  First the one and then the other gives a turn by {steps} of {n} steps clockwise. It has the order {turn}.
                </p>
                <p>
                  Together they make <b>{list.length} motions</b>, {turn} turns and {turn} reflections. {list.length === 2 * n ? "These are all motions of the polygon." : turn === 2 ? `The polygon has ${2 * n}. These four are the motions of a rectangle that is not a square.` : `The polygon has ${2 * n}. These are the motions of a regular polygon with ${turn} corners.`}
                </p>
              </>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
