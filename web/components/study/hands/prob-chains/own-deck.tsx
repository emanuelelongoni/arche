"use client";

import { useState } from "react";
import { dec } from "../numbers";
import { chance, shuffled, upto } from "./chains";
import "./chains.css";

const N = 8, END = 400, D = shuffled(N, END);
const far = (x: number) => (x < 0.05 ? "less than 0.05" : x > 99.95 ? "more than 99.95" : `about ${dec(x, 1)}`);
/** Eight cards, the top one goes to any place, and the lowest one is red. */
export default function OwnDeck() {
  const [seed, set] = useState(1);
  const [k, go] = useState(0);
  const r = chance(seed);
  let deck = Array.from({ length: N }, (_, i) => i + 1), done = 0;
  for (let i = 1; i <= k; i++) { const [top, ...rest] = deck, at = upto(r, N); if (top === N && !done) done = i; deck = [...rest.slice(0, at), top, ...rest.slice(at)]; }
  const red = deck.indexOf(N);
  return (
    <>
      <div className="duo duo--even">
        <ol className="ch-cards" aria-label="The deck from the top to the bottom">{deck.map((c, i) => <li key={c} className={c === N ? "red" : done || i > red ? "low" : ""}>{c}</li>)}</ol>
        <div className="duo__say">
          <div className="ch-do">
            <button type="button" className="btn" disabled={k >= END} onClick={() => go(k + 1)}>One move</button>
            <button type="button" className="btn" disabled={k + 10 > END} onClick={() => go(k + 10)}>Ten moves</button>
            <button type="button" className="btn" onClick={() => { set(seed + 1); go(0); }}>New deck</button>
          </div>
          <p aria-live="polite">{k ? `${k} ${k === 1 ? "move" : "moves"}. ` : "The deck is in order, and card 8 is red. "}{done ? `The red card was taken from the top in move ${done}. Since then the whole order is perfectly random.` : k ? `${N - 1 - red} ${N - 1 - red === 1 ? "card lies" : "cards lie"} below the red one.` : ""}</p>
          <p>If one knows only that there {k === 1 ? "was 1 move" : `were ${k} moves`}: the greatest difference that any event has from its chance in a perfectly random order is {far(100 * D[k])} percentage points.{k >= END ? " This run ends here. Choose “New deck” to begin again." : ""}</p>
        </div>
      </div>
    </>
  );
}
