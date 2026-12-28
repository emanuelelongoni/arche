"use client";

import { useState } from "react";
import { ASK16, ASK8, EIGHT, SIXTEEN, looks } from "./groups";
import "./hidden.css";

/** The game of the text: a hidden group, and only the numbers of homomorphisms into it. With `size=16` the cyclic groups do not help. */
export default function Hidden({ size = 8 }: { size?: number | string }) {
  const big = Number(size) === 16;
  const [groups, questions] = big ? [SIXTEEN, ASK16] : [EIGHT, ASK8];
  const [{ at, asked }, set] = useState<{ at: number; asked: number[] }>({ at: big ? 1 : 4, asked: [] });
  const left = groups.filter((G) => asked.every((q) => looks(G, questions[q]) === looks(groups[at], questions[q])));
  const last = asked.at(-1);
  const before = groups.filter((G) => asked.slice(0, -1).every((q) => looks(G, questions[q]) === looks(groups[at], questions[q])));
  const won = left.length === 1;
  const onlyCyclic = asked.length > 1 && asked.every((q) => questions[q].cyclic);
  return (
    <>
      <p>I have hidden one of these {groups.length} groups with {big ? "sixteen" : "eight"} elements. Press a group X, and I tell you how many homomorphisms there are from X to mine.</p>
      <div className="asked">
        {questions.map((q, i) => (
          <button key={q.name} type="button" disabled={asked.includes(i)} onClick={() => set({ at, asked: [...asked, i] })}>
            {q.name}
            {asked.includes(i) && (
              <>
                : <b>{looks(groups[at], q)}</b>
              </>
            )}
          </button>
        ))}
      </div>
      <div className="duo">
        <ul className="suspects">
          {groups.map((G) => (
            <li key={G.name} data-out={!left.includes(G) || undefined}>
              {G.name}
            </li>
          ))}
        </ul>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{won ? `You have won, with ${asked.length === 1 ? "one question" : `${asked.length} questions`}.` : last === undefined ? "Ask." : `${left.length} are left.`}</p>
          <p>
            {last === undefined
              ? "Every group that does not fit the answer is crossed out."
              : won
                ? `It was ${left[0].name}.`
                : before.length === left.length
                  ? onlyCyclic && big
                    ? "That told you nothing new. No cyclic group will ever tell these three apart. Stand somewhere else."
                    : `That told you nothing new. From there ${left.length === 2 ? "both" : "all of them"} look alike.`
                  : "Ask again. Where do those that are left look different?"}
          </p>
        </div>
      </div>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" onClick={() => set({ at: (at + 1 + Math.floor(Math.random() * (groups.length - 1))) % groups.length, asked: [] })}>
          Hide another one
        </button>
      </p>
    </>
  );
}
