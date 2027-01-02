"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { count } from "./draw";
import { cycles, order, power, shuffle, upTo } from "./perm";
import "./deck.css";

const SIZES = [8, 10, 32, 52, 54];

/** A whole deck after some perfect shuffles. Each card keeps the shade of the place where it began. */
export default function Deck() {
  const [{ n, m }, set] = useState({ n: 52, m: 0 });
  const s = shuffle(n);
  const now = power(s, m);
  const card = upTo(n);
  now.forEach((to, i) => (card[to] = i));
  const o = order(s);
  const home = now.filter((to, i) => to === i).length;
  const inner = card.slice(1, n - 1);
  const turned = n > 4 && inner.every((x, i) => x === n - 2 - i);
  const lengths = [...new Set(cycles(s).map((c) => c.length))].filter((l) => l > 1).sort((a, b) => a - b);
  return (
    <>
      <p>
        A deck of <Scrub value={n} min={4} max={60} step={2} px={14} label="How many cards" on={(v) => set({ n: v, m })} /> cards, after <Scrub value={m} min={0} max={60} px={12} label="How many shuffles" on={(v) => set({ n, m: v })} /> perfect {m === 1 ? "shuffle" : "shuffles"}. The top is at the left.
      </p>
      <Choose names={SIZES.map(String)} at={SIZES.indexOf(n)} on={(i) => set({ n: SIZES[i], m })} label="How many cards" />
      <div className="deck" role="img" aria-label={`From the top: ${card.join(", ")}`}>
        {card.map((c, i) => (
          <i key={i} data-one={c === 1 || undefined} style={{ "--c": `${Math.round((100 * c) / (n - 1))}%` } as React.CSSProperties} />
        ))}
      </div>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" disabled={m > 59} onClick={() => set({ n, m: m + 1 })}>
          Shuffle once more
        </button>
        <button type="button" className="btn" onClick={() => set({ n, m: 0 })}>
          Begin again
        </button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">{home === n ? (m ? `After ${count(m, "shuffle")} the deck is back.` : "The deck as it was.") : turned ? "Between the first and the last card the whole deck stands upside down." : `The orange card, from place 1, is in place ${now[1]}.`}</p>
        <p>
          {!m ? "Every card is in its place. Shuffle, and watch the orange one, the second from the top." : `${home} of ${n} cards ${home === 1 ? "is" : "are"} where ${home === 1 ? "it" : "they"} began. `}
          {m >= o && `This deck is back after every ${o} shuffles. `}
          {m >= o && `Its journeys have ${lengths.length === 1 ? `${lengths[0]} places` : `${lengths.slice(0, -1).join(", ")} or ${lengths.at(-1)} places`}, apart from the cards that never move.`}
        </p>
      </div>
    </>
  );
}
