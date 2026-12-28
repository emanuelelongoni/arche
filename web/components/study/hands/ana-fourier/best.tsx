"use client";

import { useMemo } from "react";
import { kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { Begin, drawn, FLAT, HILL, path, Pull, ROUGH, Say, TURNED } from "./parts";
import { caught, highest, meanSquare, shares, size, sum } from "./waves";

const LAST = 8;
/** The reader's function in the reading on the best approximation, shared with `start`. */
export const own = kept({ h: HILL.h, N: 1, part: 100 });

/** One wave after another joins. The shares that are found stay, and what is left shrinks. */
export default function Best() {
  const { h, N, part } = own.use();
  const all = shares(h, LAST);
  const c = all.slice(0, N + 1);
  const most = Math.max(...all.map(size), 1e-9);
  const t = part / 100;
  const last = (N ? 2 : 1) * size(all[N]) ** 2;
  const whole = meanSquare(h);
  const best = Math.max(0, whole - caught(c));
  const cost = (t - 1) ** 2 * last;
  const none = last < 1e-9;
  // So small that the sum stays in the drawing, whatever the heights are: the scale must not change while a point is pulled.
  const one = useMemo(() => 116 / Math.max(...Array.from({ length: LAST + 1 }, (_, n) => highest(n, Math.max(1, t)))), [t]);
  return (
    <>
      <p>Draw a function on the circle: pull the points up and down. Then let more waves join. Or begin with</p>
      <Begin given={[HILL, ROUGH, TURNED, FLAT]} h={h} set={(x) => own.set({ h: x })} />
      <div className="duo">
        <Pull h={h} set={(x) => own.set({ h: x })} height={390} one={one} label={`Your function and the sum of its waves up to ${N}`}>
          <path className="wv-f" d={drawn(h, one)} />
          <path className="wv-s" d={path((x) => sum(c, x, (n) => (n === N ? t : 1)), 130, one)} />
          {all.map((z, n) => (
            <g key={n}>
              <rect className={n > N ? "wv-off" : "wv-on"} x={34 + n * 48} width={22} y={362 - 84 * (size(z) / most) - 1} height={84 * (size(z) / most) + 1} />
              <text x={45 + n * 48} y={383}>
                {n}
              </text>
            </g>
          ))}
        </Pull>
        <Say tall="17em">
          <p>
            <Scrub value={N} min={0} max={LAST} px={22} label="Waves up to" on={(n) => own.set({ N: n, part: 100 })} /> is the largest <i>n</i> that is allowed.
          </p>
          <p className="big">
            Mean square of what is left: {dec(best + cost, 4)}, out of {dec(whole, 4)}.
          </p>
          <p>{none ? (N ? `Your function has nothing of the waves with n = ${N} and n = −${N}. They change nothing.` : "The average of your function is 0. The constant changes nothing.") : N ? "The orange bars that were there before are as high as before. Only the last one is new." : "So far there is only the constant, the average of your function."}</p>
          <p>
            {N ? "Of the two newest waves take" : "Of the constant take"} <Scrub value={part} min={0} max={200} step={10} px={9} label="Part of the newest share" show={(v) => `${v} %`} on={(v) => own.set({ part: v })} /> of {N ? "their shares" : "its share"}.{" "}
            {none ? "That is 0 in any case." : part === 100 ? "This is the best choice. Try another." : `What is left has grown by ${cost < 5e-5 ? "less than 0.0001" : dec(cost, 4)}. ${part === 0 || part === 200 ? `That is as much as ${N ? "these waves" : "the constant"} had brought.` : `With ${200 - part} % it would be the same.`}`}
          </p>
        </Say>
      </div>
      <p className="lab">Below the curve: the sizes of the shares for n = 0, 1, …, 8. If one of them is not 0, the largest one fills the height.</p>
    </>
  );
}
