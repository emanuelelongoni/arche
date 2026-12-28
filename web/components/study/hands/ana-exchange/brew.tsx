"use client";

import { useState } from "react";
import { dec } from "../numbers";
import { share } from "./pace";
import "./exchange.css";

const [L, S, G] = [30, 400, 20];
const X = (n: number) => L + (1 - 1 / n) * S;
type Jug = [number, number];
const cells = Array.from({ length: G * G }, (_, i) => {
  const [r, c] = [Math.floor(i / G), i % G];
  const [a, b] = [1 - (r + 0.5) / G, 1 - (c + 0.5) / G]; // 1/m and 1/n
  return { r, c, share: b / (a + b) };
});
const MOST = 24;

/** The reader pours. Each way to the corner brings its own number, or none. */
export default function Brew() {
  const [way, set] = useState<Jug[]>([[1, 3]]);
  const [m, n] = way.at(-1)!;
  const [a, b] = share(m, n);
  const full = way.length > MOST;
  const pour = (s: number, w: number) => set([...way, [m * s, n * w]]);
  const last = way.slice(-4);
  const same = (f: (p: Jug, q: Jug) => boolean) => last.length === 4 && last.slice(1).every((q, i) => f(last[i], q));
  const said = same((p, q) => q[0] === p[0])
    ? "You pour only water. If you go on like this, the share goes to 0, and you walk along a row to the right edge."
    : same((p, q) => q[1] === p[1])
      ? "You pour only syrup. If you go on like this, the share goes to 1, and you walk down a column."
      : same((p, q) => q[0] > p[0] && q[1] > p[1])
        ? `You keep the mixture. If you go on like this, you bring ${a}/${b} to the corner.`
        : "Which number do you want to bring to the corner? Or can you come to the corner without bringing any number?";
  return (
    <>
      <p>Pour as you like. Always double one of the two, or both.</p>
      <p className="hands__acts">
        <button type="button" className="drill__link" disabled={full} onClick={() => pour(2, 1)}>Double the syrup</button>
        <button type="button" className="drill__link" disabled={full} onClick={() => pour(1, 2)}>Double the water</button>
        <button type="button" className="drill__link" disabled={full} onClick={() => pour(2, 2)}>Double both</button>
        <button type="button" className="drill__link" disabled={way.length === 1} onClick={() => set([[1, 3]])}>Empty the jug</button>
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label="The table with its two edges, and your way through it">
          {cells.map(({ r, c, share: s }) => (
            <rect key={`${r},${c}`} className="mix" style={{ "--mix": `${Math.round(s * 70)}%` } as React.CSSProperties} x={L + (c * S) / G} y={L + (r * S) / G} width={S / G + 0.5} height={S / G + 0.5} />
          ))}
          <path className="hop hop-b" d={`M${way.map(([p, q]) => `${X(q).toFixed(1)} ${X(p).toFixed(1)}`).join("L")}`} />
          {way.map(([p, q], i) => (
            <circle key={i} className="dot-b" cx={X(q)} cy={X(p)} r={i === way.length - 1 ? 8 : 4} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p>
            {m} {m === 1 ? "part" : "parts"} of syrup, {n} parts of water.
          </p>
          <p className="big">The share of syrup is {b < 10000 ? `${a}/${b}` : dec(m / (m + n), 6)}.</p>
          <p>{full ? "The page stops pouring here, very close to the corner or to an edge. Empty the jug and try another way." : said}</p>
        </div>
      </div>
    </>
  );
}
