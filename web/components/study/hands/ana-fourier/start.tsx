"use client";

import { Scrub } from "../kit";
import { dec } from "../numbers";
import { own } from "./best";
import { path, Say, W } from "./parts";
import { share, size, value } from "./waves";
import { useState } from "react";

const DIALS = [1, 2, 3];
/** The same function, if one begins to count at another point: the shares turn and keep their size. */
export default function Start() {
  const { h } = own.use();
  const [at, setAt] = useState(3);
  const a = at / 24;
  const c = DIALS.map((n) => share(h, n));
  const most = Math.max(...c.map(size));
  const arm = ([x, y]: [number, number], turn: number, cx: number) => {
    const k = 52 / most;
    const [s, t] = [Math.sin(turn), Math.cos(turn)];
    return `M${cx} 330L${(cx + k * (x * t - y * s)).toFixed(1)} ${(330 - k * (x * s + y * t)).toFixed(1)}`;
  };
  return (
    <>
      <p>
        This is the function that you drew above. Begin to count <Scrub value={at} min={0} max={24} px={12} label="Where to begin, in parts of 24" show={(v) => dec(v / 24, 3)} on={setAt} /> of a round further on.
      </p>
      <div className="duo">
        <svg viewBox={`0 0 ${W} 410`} className="art art--square" role="img" aria-label="Your function, shifted, and three of its shares as arrows">
          <path className="axis" d={`M14 130H${W - 14}`} />
          <path className="wv-old" d={path((x) => value(h, x))} />
          <path className="wv-t" d={path((x) => value(h, x + a))} />
          {DIALS.map((n, i) => (
            <g key={n}>
              <circle className="wv-edge" cx={80 + 150 * i} cy={330} r={52} />
              {size(c[i]) > 1e-6 && (
                <>
                  <path className="wv-old" d={arm(c[i], 0, 80 + 150 * i)} />
                  <path className="wv-arm" d={arm(c[i], 2 * Math.PI * n * a, 80 + 150 * i)} />
                </>
              )}
              <text x={80 + 150 * i} y={404}>
                n = {n}
              </text>
            </g>
          ))}
        </svg>
        <Say tall="9em">
          {most < 1e-6 ? (
            <p className="big">Your function has none of these three waves. There is no arrow that could turn.</p>
          ) : (
            <>
              <p className="big">{at % 24 ? "Every arrow has turned, and none has changed its length." : at ? "A full round. Everything is as before." : "Nothing is moved yet."}</p>
              <p>
                By {dec(15 * at, 0)}° for <i>n</i> = 1, by {dec(30 * at, 0)}° for <i>n</i> = 2 and by {dec(45 * at, 0)}° for <i>n</i> = 3: the faster the wave, the further it turns.
              </p>
            </>
          )}
        </Say>
      </div>
      <p className="lab">Light: before. Below, the shares of the first three waves as arrows. If there is an arrow, the longest one reaches the rim.</p>
    </>
  );
}
