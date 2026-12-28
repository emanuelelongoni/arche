"use client";

import { Choose, kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { block, cut } from "./more";
import { Say, W } from "./parts";

const SIZES = [3, 10, 30, 400];
const own = kept({ i: 1, N: 30 });
/** Places of the round, and more of them near 0: there the waves of a large block make narrow peaks, with a distance of about 1/n. */
const places = (n: number) => [...Array.from({ length: 321 }, (_, i) => i / 320 - 0.5), ...Array.from({ length: 161 }, (_, i) => (i - 80) / (8 * n))].filter((x) => Math.abs(x) <= 0.5).sort((x, y) => x - y);

/** The block Q_n, and what a partial sum keeps of it. */
export default function Cut() {
  const { i, N } = own.use();
  const n = SIZES[i];
  const step = Math.max(1, Math.round(n / 10));
  const at0 = cut(n, N, 0);
  const X = (m: number) => +(20 + ((m - n + step) / (2 * n + 2 * step)) * 420).toFixed(1);
  const Y = (v: number) => +(236 - v * 31).toFixed(1);
  const bars = (from: number, to: number) => Array.from({ length: Math.max(0, to - from + 1) }, (_, k) => from + k).map((m) => `M${X(m)} 70V${(70 - 56 * block(n, m)).toFixed(1)}`).join("");
  const line = (M: number) => `M${places(n).map((x) => `${(230 + x * 420).toFixed(1)} ${Y(cut(n, M, x))}`).join("L")}`;
  return (
    <>
      <Choose names={SIZES.map((s) => `Q with n = ${s}`)} at={i} on={(k) => own.set({ i: k, N: 3 * SIZES[k] })} label="Size of the block" />
      <div className="duo">
        <div>
          <svg viewBox={`0 0 ${W} 140`} className="art art--square" role="img" aria-label="The shares of the block and the cut">
            <path className="axis" d={`M14 70H${W - 14}`} />
            <path className="wv-old" strokeWidth={Math.max(1, Math.min(8, 130 / n))} style={{ strokeWidth: Math.max(1, Math.min(8, 130 / n)) }} d={bars(Math.max(n, N + 1), 3 * n)} />
            <path className="wv-s" style={{ strokeWidth: Math.max(1, Math.min(8, 130 / n)) }} d={bars(n, Math.min(N, 3 * n))} />
            <path className="goal" strokeDasharray="7 6" d={`M${X(N + 0.5)} 6V134`} />
          </svg>
          <svg viewBox={`0 0 ${W} 262`} className="art art--square" role="img" aria-label="The size of the block and of its kept part at each place">
            <path className="axis" d={`M14 236H${W - 14}`} />
            <path className="wv-edge" d={`M14 ${Y(2 * Math.PI)}H${W - 14}`} />
            <path className="wv-old" d={line(3 * n)} />
            <path className="wv-s" d={line(N)} />
            <text x={230} y={258}>
              0
            </text>
          </svg>
        </div>
        <Say tall="14em">
          <p>
            Keep the frequencies up to <i>N</i> = <Scrub value={N} min={n - step} max={3 * n} step={step} px={12} label="N" on={(v) => own.set({ N: v })} />.
          </p>
          <p className="big">At 0 the kept part has the size {dec(at0, 3)}.</p>
          <p>
            {N >= 3 * n
              ? "Everything is kept, and at 0 all cancels. Move the cut to the left."
              : N < n
                ? "Nothing is kept."
                : N === 2 * n || N === 2 * n - 1
                  ? `The cut is in the middle. No cut leaves more: 1 + 1/2 + … + 1/${n}.${n === 400 ? " Now this is more than 2π, the bound for the whole block." : " With a larger block it is more."}`
                  : N < 2 * n
                    ? "Only positive shares are kept so far."
                    : "Some of the negative shares are kept, too, and they take away from the sum."}
          </p>
        </Say>
      </div>
      <p className="lab">Above, the shares in the order of the frequencies: orange is kept. Below, the size of the whole block (light) and of the kept part (orange) calculated at some hundred places of the round and joined by lines. Dotted: 2π.</p>
    </>
  );
}
