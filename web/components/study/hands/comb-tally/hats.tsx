"use client";

import { useState } from "react";
import { Scrub, kept } from "../kit";
import { dec } from "../numbers";
import { count } from "../grp-permutations/draw";
import { mixed, upTo } from "../grp-permutations/perm";
import { nobody } from "./count";

/** Twenty evenings, always the same, so that there is something to see at the beginning. */
const twenty = () => {
  let x = 7;
  const seen = Array<number>(11).fill(0);
  for (let i = 0; i < 20; i++) seen[mixed(10, () => (x = (x * 16807) % 2147483647) / 2147483647).filter((y, j) => y === j).length]++;
  return seen;
};
const store = kept({ n: 10, seen: twenty() });

/** People take their hats in the dark, evening after evening. */
export default function Hats() {
  const { n, seen } = store.use();
  const [last, show] = useState<number[]>([]);
  const nights = seen.length ? seen.reduce((a, b) => a + b, 0) : 0;
  const lucky = seen.reduce((s, x, k) => s + k * x, 0);
  const go = (times: number) => {
    const now = [...upTo(n + 1).map((k) => seen[k] ?? 0)];
    let p: number[] = [];
    for (let i = 0; i < times; i++) {
      p = mixed(n, Math.random);
      now[p.filter((x, j) => x === j).length]++;
    }
    show(p);
    store.set({ seen: now });
  };
  const most = Math.max(1, ...seen);
  const H = 130;
  return (
    <>
      <p>
        <Scrub value={n} min={1} max={60} px={9} label="How many people" on={(v) => { show([]); store.set({ n: v, seen: [] }); }} /> {n === 1 ? "person takes a hat" : "people take their hats"} in the dark.
      </p>
      <div className="duo">
        <svg viewBox="0 0 400 200" className="art art--square rings" role="img" aria-label={`On how many evenings 0, 1, 2, … people got their own hat: ${seen.slice(0, 8).join(", ") || "none so far"}`}>
          <path className="axis" d={`M16 ${H + 30}H384`} />
          {upTo(8).map((k) => {
            const h = ((seen[k] ?? 0) / most) * H;
            return (
              <g key={k}>
                <rect x={26 + 45 * k} y={H + 30 - h} width={32} height={h} className={k ? "bar" : "found"} />
                <text x={42 + 45 * k} y={H + 56} className="small">{k}</text>
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            Nobody is lucky with the chance {dec(nobody(n), n > 9 ? 8 : 6)}.
          </p>
          <p>
            {nights
              ? `${count(nights, "evening")}. Nobody got their own hat on ${seen[0]}, that is ${dec(seen[0] / nights, 3)} of all. On average ${dec(lucky / nights, 2)} people were lucky${last.length && nights < 20 ? `, and on the last one ${last.filter((x, j) => x === j).length}` : ""}.`
              : "The columns will show on how many evenings 0, 1, 2, … people got their own hat."}
          </p>
          <p className="hands__acts">
            <button type="button" className="btn btn--primary" onClick={() => go(1)}>One evening</button>
            <button type="button" className="btn" onClick={() => go(1000)}>A thousand evenings</button>
          </p>
        </div>
      </div>
    </>
  );
}
