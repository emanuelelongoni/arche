"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Say } from "../prob-shared/parts";
import "./chance.css";

const MINE = [1, 3, 7, 50, 1000, 1_000_000];
const name = (v: number) => v.toLocaleString("en").replaceAll(",", " ");
/** A share of the whole as a percentage: exact if ten decimals are enough, and otherwise never rounded to 0 or to 100. */
const per = (part: number, whole: number) => {
  const v = (100 * part) / whole;
  for (let d = 0; d <= 10; d++) if (Math.abs(Number(v.toFixed(d)) - v) < 1e-13) return `${v.toFixed(d)} per cent`;
  for (let d = 0; d < 14; d++) {
    const t = v.toFixed(d);
    if ((Number(t) > 0 || part === 0) && (Number(t) < 100 || part === whole)) return `about ${t} per cent`;
  }
  return "nearly all";
};

/** One number is held fast while the draw reaches further and further. Then numbers are really drawn. */
export default function OwnNumber() {
  const [at, hold] = useState(2);
  const [zeros, reach] = useState(1);
  const [drawn, draw] = useState<number[]>([]);
  const k = MINE[at];
  const n = 10 ** zeros;
  const inside = k <= n;
  const small = drawn.filter((d) => d <= k).length;
  return (
    <>
      <p>
        Both of us draw from 1 to <Scrub value={zeros} min={1} max={12} px={18} label="The end of the draw, as a power of ten" show={(z) => name(10 ** z)} on={(z) => { reach(z); draw([]); }} />. Suppose that mine is <Scrub value={at} min={0} max={MINE.length - 1} px={26} label="My number" show={(i) => name(MINE[i])} on={hold} />.
      </p>
      <div className="duo">
        <div>
          <svg viewBox="0 0 330 96" className="art" role="img" aria-label={`The numbers from 1 to ${name(n)} on a line, ${inside ? `with mine at ${name(k)}` : "and mine is not among them"}${drawn.length ? `, and ${drawn.length} drawn numbers` : ""}`}>
            <path className="pc-floor" d="M15 54H315" />
            {inside && <rect className="pc-cell" x={15 + (300 * k) / n} y={42} width={300 - (300 * k) / n} height={12} />}
            {drawn.map((d, i) => <circle key={i} className="pc-seen" cx={15 + (300 * d) / n} cy={34 - 5 * (i % 5)} r={2.6} />)}
            {inside && <path className="pc-foot" d={`M${15 + (300 * k) / n} 57l-6 12h12z`} />}
            <text className="pc-tick" x={15} y={92} style={{ textAnchor: "start" }}>0</text>
            <text className="pc-tick" x={315} y={92} style={{ textAnchor: "end" }}>{name(n)}</text>
          </svg>
          <div className="hands__acts">
            <button type="button" className="btn" onClick={() => draw([...drawn, ...Array.from({ length: 50 }, () => 1 + Math.floor(Math.random() * n))].slice(-1000))}>
              {drawn.length ? "Draw fifty more" : "Really draw mine, fifty times"}
            </button>
          </div>
        </div>
        <Say tall={9.6} narrow={15}>
          {inside ? (
            <>
              <p className="big">Yours is larger with the chance {per(n - k, n)}.</p>
              <p>Before I look at mine, you win with {n > 10 ? "a chance just below 50 per cent" : `the chance ${per(n - 1, 2 * n)}`}, and so do I.</p>
              <p>{drawn.length ? `Of ${name(drawn.length)} real draws ${small ? `${name(small)}` : "none"} gave me a number up to ${name(k)}.` : `But how often is mine at most ${name(k)}?`}</p>
            </>
          ) : (
            <p className="big">So large a number cannot be drawn here.</p>
          )}
        </Say>
      </div>
    </>
  );
}
