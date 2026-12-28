"use client";

import { kept } from "../kit";
import { dec } from "../numbers";
import { Begin, drawn, FLAT, Pull, ROUGH, Say, W, type Given } from "./parts";
import { constant, jump, shares, size } from "./waves";

const SAW: Given = { name: "a jump", h: Array.from({ length: 13 }, (_, j) => +(0.6 - j / 10).toFixed(1)) };
const ROOF: Given = { name: "a corner", h: [1, 0.7, 0.4, 0.1, -0.2, -0.5, -0.8, -0.5, -0.2, 0.1, 0.4, 0.7, 1] };
const own = kept({ h: SAW.h });
const LAST = 36;

/** The height of a bar. What is only the rounding of a 0 has none. */
const bar = (v: number, most: number) => (v < 1e-9 ? 0 : Math.max(1, 78 * (v / most)));

/** The shares times n, and times n²: which of the two rows dies out? */
export default function Speed() {
  const { h } = own.use();
  const c = shares(h, LAST).slice(1).map(size);
  const rows = [c.map((v, i) => v * (i + 1)), c.map((v, i) => v * (i + 1) ** 2)];
  const J = Math.abs(jump(h));
  const jumps = J > 0.01;
  const flat = constant(h);
  return (
    <>
      <p>Draw a function on one round. The two ends can be pulled apart: then there is a jump. Or begin with</p>
      <Begin given={[SAW, ROOF, ROUGH, FLAT]} h={h} set={(x) => own.set({ h: x })} />
      <div className="duo">
        <Pull h={h} jumps set={(x) => own.set({ h: x })} label="Your function on one round">
          <path className="wv-f" d={drawn(h)} />
        </Pull>
        <svg viewBox={`0 0 ${W} 260`} className="art art--square" role="img" aria-label="The shares times n, and times n squared">
          {rows.map((r, k) => {
            const most = Math.max(...r, 1e-9);
            return (
              <g key={k}>
                <path className="axis" d={`M10 ${k ? 238 : 108}H${W - 10}`} />
                {r.map((v, i) => (
                  <rect key={i} className={k ? "wv-green" : "wv-on"} x={16 + i * 12} width={7} y={(k ? 238 : 108) - bar(v, most)} height={bar(v, most)} />
                ))}
                <text data-start="" x={16} y={k ? 146 : 16}>
                  {k ? "n² times the size of the share" : "n times the size of the share"}
                </text>
              </g>
            );
          })}
        </svg>
      </div>
      <Say tall="6em">
        <p className="big">{flat ? "A constant has no share of any of these waves." : jumps ? `A jump by ${dec(J, 1)}. The upper row does not tend to 0.` : "No jump. The upper row tends to 0."}</p>
        <p>
          {flat
            ? "Both rows are empty."
            : jumps
              ? `It tends to the height of the jump divided by 2π, here ${dec(J / (2 * Math.PI), 3)}. So the lower row grows beyond all bounds. The corners leave something of the size 1/n², and in the upper row nothing of it is left in the end.`
              : "The ends meet, and only corners are left. They leave something of the size 1/n². So the lower row does not die out. It even repeats itself after twelve bars, because your corners lie at twelfths of the round."}
        </p>
      </Say>
      <p className="lab">n goes from 1 to {LAST}. In each row the largest bar fills the height.</p>
    </>
  );
}
