"use client";

import { useState } from "react";
import { dec } from "../numbers";
import { Pull, Say, scale } from "../ana-ends/draw";
import { grown } from "./rooms";

const M = 20;
const X = scale(0, M + 1, 30, 570);

/** An echo c times as strong is taken away, and what becomes of small errors. */
export default function Echo() {
  const [c, put] = useState(0.8);
  const bars = Array.from({ length: M + 1 }, (_, m) => grown(c, m));
  const limit = c < 1 ? 1 / (1 - c) : null;
  const top = Math.max(bars[M], limit !== null && limit < 1.6 * bars[M] ? limit : 0, 4);
  const Y = scale(0, top, 230, 30);
  return (
    <>
      <p>The room adds one echo, c times as strong as the sound. You take it away, but each number of your recording is wrong by up to 1/1000, in the worst way.</p>
      <div className="duo">
        <svg viewBox="0 0 600 262" className="art" role="img" aria-label={`The error after ${M} rounds is ${dec(bars[M], 1)} thousandths`}>
          <path className="axis" d="M30 230H570" />
          {bars.map((v, m) => (
            <rect key={m} x={(X(m) + 3).toFixed(1)} y={Y(v).toFixed(1)} width={19.7} height={(230 - Y(v)).toFixed(1)} className="bar" />
          ))}
          {c > 0 && limit !== null && limit <= top && <path className="goal" strokeDasharray="7 6" d={`M30 ${Y(limit).toFixed(1)}H570`} />}
          {[0, 5, 10, 15, 20].map((m) => (
            <text key={m} x={(X(m) + 12.9).toFixed(1)} y={256}>
              {m}
            </text>
          ))}
        </svg>
        <Say tall="12em">
          <p className="big">
            After {M} rounds the error is {dec(bars[M])} thousandths.
          </p>
          <p>
            {c === 0
              ? "There is no echo, and nothing to take away."
              : limit !== null
              ? `However long the recording is, it stays below ${dec(limit, limit < 10 ? 2 : 0)} thousandths${limit <= top ? ", the broken line" : ", but that is far above this picture"}.`
              : c === 1
                ? "Every round adds one thousandth more. No bound holds for every length."
                : `Every round multiplies the last error by more than ${dec(c)}. The recording drowns in its own errors.`}
          </p>
        </Say>
      </div>
      <Pull name="The strength of the echo" says={`c = ${dec(c)}`} value={c} min={0} max={1.4} step={0.05} on={(v) => put(Math.round(v * 100) / 100)} />
    </>
  );
}
