"use client";

import { useState } from "react";
import { Act, Said, round } from "../ana-shared/plot";
import { answer, balance, sums, way, type Turn } from "./shares";

const big = (v: number) => (v < 1e9 ? Math.round(v).toLocaleString("en-US") : v < 1e12 ? `${(v / 1e9).toFixed(1)} billion` : `${(v / 1e12).toFixed(v < 1e13 ? 1 : 0)} thousand billion`);
/** Counts below 1e9 are exact. Larger ones are rounded, and the words say so. */
const about = (v: number) => (v < 1e9 ? "" : "about ");
const BEGIN: Turn[] = [{ who: "you", heads: 500, tails: 500 }];
const TURNS = 6;

/** The game with a sequence of heads and tails: the reader wants a limit, the page does not. */
export default function CoinGame() {
  const [turns, setTurns] = useState<Turn[]>(BEGIN);
  const [heads, all] = sums(turns);
  const mine = turns.filter((t) => t.who === "I").length;
  const reply = (yours: Turn[]) => {
    const now = [...turns, ...yours];
    const [h, n] = sums(now);
    setTurns([...now, answer(h, n, mine % 2 === 0)]);
  };
  const last = turns[turns.length - 1];
  const line = way(turns);
  const far = Math.log10(Math.max(all, 1e4));
  const X = (n: number) => 60 + (Math.log10(n) / far) * 860;
  const Y = (s: number) => 190 - 160 * s;
  const over = mine >= TURNS;
  return (
    <>
      <svg viewBox="0 0 960 230" className="art" role="img" aria-label={`The share of heads during ${about(all)}${big(all)} results`}>
        {[0, 0.5, 1].map((s) => (
          <g key={s}>
            <path className={s === 0.5 ? "rl-dash" : "axis"} d={`M60 ${Y(s)}H920`} />
            <text x={48} y={Y(s) + 6} className="rl-right">
              {s === 0.5 ? "½" : s}
            </text>
          </g>
        ))}
        {/* Each part of the way in the colour of the player who wrote it. */}
        {turns.map((t, i) => {
          const m = t.heads + t.tails;
          const at = sums(turns.slice(0, i))[1];
          const part = line.filter(([n]) => n >= at - 1e-6 * at && n <= (at + m) * (1 + 1e-9));
          return m ? <path key={i} className={t.who === "I" ? "rl-b" : "rl-a"} d={"M" + part.map(([n, s]) => `${round(X(Math.max(1, n)))} ${round(Y(s))}`).join("L")} /> : null;
        })}
        <text x={920} y={222} className="rl-right">
          {about(all)}
          {big(all)} results
        </text>
      </svg>
      <Said tall="7.5em">
        <p className="big">{last.who === "you" ? "You have written 1000 results, heads and tails in turn." : `I have written ${about(last.heads + last.tails)}${big(last.heads + last.tails)} ${last.heads ? "heads" : "tails"}. Now the share of heads is ${about(last.heads + last.tails)}${last.heads ? "99" : "1"} in a hundred.`}</p>
        <p className="hands__acts">
          {last.who === "you" && <Act on={() => reply([])}>Now I write</Act>}
          {last.who === "I" && !over && (
            <>
              <Act on={() => reply([balance(heads, all)])}>Bring it back to one half</Act>
              <Act
                on={() => {
                  const b = balance(heads, all);
                  const n = all + b.heads + b.tails;
                  reply([b, { who: "you", heads: n * 5, tails: n * 5 }]);
                }}
              >
                Bring it back and add ten times as many, heads and tails in turn
              </Act>
            </>
          )}
          {last.who === "I" && <Act on={() => setTurns(BEGIN)}>Begin again</Act>}
        </p>
        {over && <p>It could go on like this for ever. No finite part that you write can bind me.</p>}
      </Said>
      <p className="lab">Along the line equal steps multiply the number of results by the same factor. Green is yours, brown is mine. Where heads and tails come in turn, the line is drawn through the share after each pair.</p>
    </>
  );
}
