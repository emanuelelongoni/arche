"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { Say, about, equals, round } from "../prob-shared/parts";
import { heads, rho, wrongWins } from "./duel-odds";

const small = (x: number) => (x > 0 && x < 0.0005 ? "less than 0.0005" : about(x, 3));

/** Two coins: how often the wrong one explains the tosses at least as well as the true one, and the bound. */
export default function Duel() {
  const [{ p, q, n }, put] = useState({ p: 0.5, q: 0.7, n: 20 });
  const all = heads(n, p, q);
  const [win, r] = [wrongWins(n, p, q), rho(p, q)];
  const high = Math.max(...all.map((h) => h.chance));
  const step = 540 / (n + 1);
  const from = all.findIndex((h) => h.wrong);
  const coin = (value: number, label: string, on: (v: number) => void) => <Scrub value={value} min={0.05} max={0.95} step={0.05} px={16} label={label} show={(v) => dec(v)} on={(v) => on(Math.round(v * 100) / 100)} />;
  const equal = p === q;
  return (
    <>
      <p>
        The true coin shows heads with the chance {coin(p, "Chance of heads for the true coin", (v) => put({ p: v, q, n }))}, and the wrong law says {coin(q, "Chance of heads that the wrong law names", (v) => put({ p, q: v, n }))}. The coin is tossed <Scrub value={n} min={1} max={100} px={7} label="Number of tosses" on={(v) => put({ p, q, n: v })} /> {n === 1 ? "time" : "times"}.
      </p>
      <div className="duo">
        <svg viewBox="0 0 600 300" className="art" role="img" aria-label="Chance of each number of heads for the true coin">
          <path className="axis" d="M26 250H574" />
          {all.map((h) => (
            <rect key={h.k} className={h.wrong ? "pb-bar pb-bar--other" : "pb-bar"} x={round(30 + h.k * step + step * 0.1)} width={round(step * 0.8)} y={round(250 - (215 * h.chance) / high)} height={round((215 * h.chance) / high)} />
          ))}
          <text x={round(30 + step / 2)} y={288}>
            0
          </text>
          <text x={round(570 - step / 2)} y={288}>
            {n}
          </text>
          <text x={300} y={288}>
            heads
          </text>
        </svg>
        <Say tall={12.2} narrow={18.4}>
          {equal ? (
            <>
              <p className="big">There is no duel.</p>
              <p>
                Both laws say the same, so <i>ρ</i> = 1 and <i>R</i> is always 1. However often you toss, nothing can tell them apart.
              </p>
            </>
          ) : (
            <>
              <p className="big">
                The wrong law is at least as good with the chance {small(win)}.
              </p>
              <p>
                This happens for {q > p ? (from === n ? `${n} heads only` : `${from} heads or more`) : (() => {
                  const last = all.filter((h) => h.wrong).length - 1;
                  return last ? `${last} heads or fewer` : "0 heads only";
                })()}, the bars in the other colour. Here <i>ρ</i> {equals(r, 3)}, and the bound <i>ρⁿ</i> is {small(r ** n)}.{" "}
                {r ** n > 0.3 && n > 1 ? "The bound alone does not promise a small chance here. Compare it with the chance itself." : ""}
              </p>
            </>
          )}
        </Say>
      </div>
    </>
  );
}
