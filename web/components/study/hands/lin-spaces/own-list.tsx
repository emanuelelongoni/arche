"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { Combination, Ratio, whole } from "../lin-shared/parts";
import { mod } from "../lin-shared/exact";
import { PRIMES, byPowers, good, parts, period, powers, sum, type Start } from "./lists";
import { list } from "./own";
import "./own-list.css";

const BLOCKS: [Start, Start][] = [
  [[1, 0], [0, 1]],
  [[1, 1], [1, 2]],
  [[1, 2], [2, 4]],
];
const term = (n: number) => (n < 0 ? `(${signed(n)})` : `${n}`);

const Own = () => {
  const { x, y } = list.use();
  return (
    <>
      <Scrub value={x} min={-9} max={9} label="The first number of your list" on={(v) => list.set({ x: v })} />, <Scrub value={y} min={-9} max={9} label="The second number of your list" on={(v) => list.set({ y: v })} />
    </>
  );
};

/** The reader's own list, made of two others. */
function Blocks() {
  const { x, y } = list.use();
  const [at, choose] = useState(0);
  const [free, setFree] = useState<[Start, Start]>([[1, 3], [2, -1]]);
  const [s, t] = BLOCKS[at] ?? free;
  const c = parts(s, t, [x, y]);
  const [A, B, own] = [good(...s), good(...t), good(x, y)];
  const [N, M] = at ? ["G", "H"] : ["E", "F"];
  const pull = (i: 0 | 1, j: 0 | 1) => <Scrub value={free[i][j]} min={-5} max={5} label={`Term ${j + 1} of ${"GH"[i]}`} on={(v) => setFree(free.map((l, k) => (k === i ? l.map((n, m) => (m === j ? v : n)) : l)) as [Start, Start])} />;
  // The two parts of each term, as heights.
  const heights = c && [A, B].map((l, k) => l.map((n) => (n * c[k][0]) / c[k][1]));
  // Two parts of different signs stand side by side, two of the same sign on top of each other.
  const tops = [...own, ...(heights ?? []).flat()];
  const [low, high] = [Math.min(0, ...tops), Math.max(0, ...tops)];
  const H = (v: number) => (v / (high - low || 1)) * 236;
  const floor = 10 + H(high);
  return (
    <>
      <p>
        Your list begins with <Own />. Build it from
      </p>
      <Choose names={["1, 0 and 0, 1", "1, 1 and 1, 2", "1, 2 and 2, 4", "two of your own"]} at={at} on={choose} label="The two lists to build from" />
      {at === 3 && (
        <p>
          <i>G</i> begins with {pull(0, 0)}, {pull(0, 1)}, and <i>H</i> with {pull(1, 0)}, {pull(1, 1)}.
        </p>
      )}
      <svg viewBox="0 0 960 288" className="art" role="img" aria-label={`Ten terms: ${own.map(signed).join(", ")}`}>
        <path d={`M10 ${floor}H950`} className="axis" />
        {own.map((v, i) => {
          const X = 58 + i * 94;
          const [p, r] = heights ? [heights[0][i], heights[1][i]] : [0, 0];
          const same = p * r >= 0;
          const box = (from: number, to: number, cls: string, dx: number, w: number) => <rect x={X + dx} y={floor - Math.max(H(from), H(to))} width={w} height={Math.abs(H(to) - H(from))} className={cls} />;
          return (
            <g key={i}>
              {heights ? (
                <>
                  {box(0, p, "bar", same ? -26 : -27, same ? 52 : 26)}
                  {box(same ? p : 0, same ? p + r : r, "bar bar--two", same ? -26 : 1, same ? 52 : 26)}
                </>
              ) : (
                box(0, v, "bar bar--none", -26, 52)
              )}
              <text x={X} y={280} className={i === 6 ? "num--goal" : undefined}>
                {signed(v)}
              </text>
            </g>
          );
        })}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        {c ? (
          <>
            <p className="big">
              Your list is <Combination of={[{ c: c[0], v: N }, { c: c[1], v: M }]} />.
            </p>
            <p>
              The seventh terms of <i>{N}</i> and <i>{M}</i> are {signed(A[6])} and {signed(B[6])}, and their sums of ten are {whole(sum(A))} and {whole(sum(B))}. So your seventh term is <Ratio v={c[0]} /> · {term(A[6])} + <Ratio v={c[1]} /> · {term(B[6])} = {signed(own[6])}, and your sum is <Ratio v={c[0]} /> · {term(sum(A))} + <Ratio v={c[1]} /> · {term(sum(B))} = {whole(sum(own))}.
            </p>
          </>
        ) : (
          <>
            <p className="big">From these two you cannot build it.</p>
            <p>{[...s, ...t].some(Boolean) ? "One of the two is a multiple of the other. So all that they make together are multiples of one list, and yours is not among them." : "Both lists have only zeros, and so has everything that they make."}</p>
          </>
        )}
      </div>
    </>
  );
}

/** The reader's own list as remainders, taken apart into two lists of powers. */
function Rounds() {
  const { x, y } = list.use();
  const [which, choose] = useState(0);
  const [k, setK] = useState(10);
  const { p, roots } = PRIMES[which];
  const c = byPowers(p, roots, x, y);
  const rows = roots.map((l, i) => powers(l, c[i], p, k));
  const own = rows[0].map((v, i) => mod(v + rows[1][i], p));
  const home = roots.map((l) => k % period(l, p) === 0);
  const s = [own, ...rows].map((r) => mod(sum(r), p));
  const row = (r: number[], name: React.ReactNode, i: number) => (
    <div className="rounds__row">
      <span>{name}</span>
      <span className="rounds__list">
        {r.map((v, j) => (
          <i key={j}>{v}</i>
        ))}
      </span>
      <b data-home={!s[i] || undefined}>{s[i]}</b>
    </div>
  );
  return (
    <>
      <p>
        Your list begins with <Own />. Take the remainders by
      </p>
      <Choose names={PRIMES.map((o) => o.p)} at={which} on={choose} label="Remainders on division by" />
      <p>
        and add the first <Scrub value={k} min={1} max={28} px={12} label="How many terms are added" on={setK} /> {k === 1 ? "term" : "terms"}.
      </p>
      <div className="rounds">
        <div className="rounds__row rounds__head">
          <span />
          <span />
          <b>sum</b>
        </div>
        {row(own, "your list", 0)}
        {roots.map((l, i) => (
          <div key={l}>{row(rows[i], <>{c[i]} times the powers of {l}</>, i + 1)}</div>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p className="big">{home[0] && home[1] ? `After ${k} steps both are home, and every list has the sum 0.` : home[0] || home[1] ? `Only the powers of ${roots[home[0] ? 0 : 1]} are home.` : "Neither of the two is home yet."}</p>
        <p>
          {home[0] && home[1]
            ? `So ${p} divides the sum of the first ${k} terms, whatever the two whole numbers at the beginning are.`
            : s[0]
              ? `The sum of your ${k === 1 ? "term" : `${k} terms`} is ${s[0]}. Pull at the number of terms.`
              : "The sum of your list is 0, but only by the choice of its two numbers. With other numbers it need not be."}
        </p>
      </div>
    </>
  );
}

/** The reader's own list: built from two others (`blocks`), and as remainders (`rounds`). */
export default function OwnList({ show = "blocks" }: { show?: "blocks" | "rounds" }) {
  return show === "blocks" ? <Blocks /> : <Rounds />;
}
