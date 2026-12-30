"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { GROUPS, cycles, table } from "./lost";
import { Word } from "./word";
import "./free.css";

const LONG = 8;
const TRY: [string, string][] = [["abbab", "bab"], ["aa", "b"], ["a", "babAB"], ["aab", "abb"], ["a", "bbbbbbb"]];

/** All pairs of a small finite group. Two words send each pair to a new one: which pairs come out? */
export default function Pairs() {
  const [n, go] = useState(0);
  const [words, write] = useState<[string, string]>(TRY[0]);
  const [which, turn] = useState(0);
  const [here, press] = useState(8);
  const { all } = GROUPS[n];
  const m = all.length;
  const to = table(all, ...words);
  const hit = new Set(to);
  const s = 288 / m;
  const mid = (k: number) => [6 + ((k % m) + 0.5) * s, 6 + (Math.floor(k / m) + 0.5) * s];
  const [p, q] = [mid(here), mid(to[here])];
  const from = to.filter((k) => k === to[here]).length;
  const name = (k: number) => `(${cycles(all[Math.floor(k / m)])}, ${cycles(all[k % m])})`;
  const change = (w: string) => write(which ? [words[0], w] : [w, words[1]]);
  return (
    <>
      <Choose names={GROUPS.map((g) => g.name)} at={n} on={(i) => (go(i), press(8))} label="Which group" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square lost" role="img" aria-label={`The ${m * m} pairs of elements. ${hit.size} of them come out`} onClick={(e) => {
          const r = e.currentTarget.getBoundingClientRect();
          const [j, i] = [((e.clientX - r.left) / r.width) * 300, ((e.clientY - r.top) / r.height) * 300].map((v) => Math.min(m - 1, Math.max(0, Math.floor((v - 6) / s))));
          press(i * m + j);
        }}>
          {to.map((_, k) => (
            <rect key={k} className={hit.has(k) ? "lost__cell lost__cell--hit" : "lost__cell"} x={6 + (k % m) * s + 1} y={6 + Math.floor(k / m) * s + 1} width={s - 2} height={s - 2} rx={3} />
          ))}
          <rect className="lost__old" x={p[0] - s / 2 + 1} y={p[1] - s / 2 + 1} width={s - 2} height={s - 2} rx={3} />
          <path className="lost__way" d={`M${p.join(" ")}L${q.join(" ")}`} />
          <circle className="lost__new" cx={q[0]} cy={q[1]} r={Math.min(7, s / 3.4)} />
        </svg>
        <div>
          <div className="choose" role="group" aria-label="Which word do you write">
            {["x", "y"].map((c, i) => (
              <button key={c} type="button" aria-pressed={which === i} onClick={() => turn(i)}>
                <i>{c}</i> = <Word w={words[i]} powers />
              </button>
            ))}
          </div>
          <div className="choose" role="group" aria-label="Go on with this word">
            {[..."aAbB"].map((c) => (
              <button key={c} type="button" disabled={words[which].length >= LONG} onClick={() => change(words[which] + c)}>
                <Word w={c} />
              </button>
            ))}
            <button type="button" onClick={() => change("")}>
              Empty
            </button>
          </div>
          <div className="choose" role="group" aria-label="Words to try">
            {TRY.map((t) => (
              <button key={t.join()} type="button" onClick={() => write(t)}>
                <Word w={t[0]} powers />, <Word w={t[1]} powers />
              </button>
            ))}
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
            <p>
              {hit.size === m * m ? `All ${m * m} pairs come out, so none is lost.` : `Only ${hit.size} of the ${m * m} pairs come out. The pale ones are lost, so these two words do not generate the free group.`}
            </p>
            <p>
              The pair {name(here)} becomes {name(to[here])}. {from === 1 ? "No other pair becomes this one." : `In all ${from} pairs become this one.`}
            </p>
          </div>
          <div className="choose">
            <button type="button" onClick={() => press((here + 1) % (m * m))}>
              Next pair
            </button>
          </div>
        </div>
      </div>
    </>
  );
}
