"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { ASKED, HOME, ROUND, away, dark, free, moved } from "./board";
import { count } from "./draw";
import "./fifteen.css";

const GIVEN = [
  { name: "14 and 15 exchanged", b: ASKED },
  { name: "three tiles moved round", b: ROUND },
];

/** The board that can be moved. It counts the moves, and says what the colour of the empty cell knows about them. */
export default function Fifteen() {
  const [which, choose] = useState(0);
  const [{ b, m }, set] = useState({ b: GIVEN[0].b, m: 0 });
  const e = b.indexOf(0);
  const home = b.join() === HOME.join();
  const begin = (i: number) => {
    choose(i);
    set({ b: GIVEN[i].b, m: 0 });
  };
  const go = (i: number) => i >= 0 && i < 16 && free(b, i) && set({ b: moved(b, i), m: m + 1 });
  const wrong = b.filter((t, i) => t && t !== HOME[i]).length;
  const odd = (n: number) => (n % 2 ? "odd" : "even");
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={which} on={begin} label="How the tiles lie at the beginning" />
      <div className="duo">
        <div
          className="tiles"
          role="group"
          aria-label="The board. A tile beside the empty cell can be pressed. With the arrow keys a tile moves into the empty cell."
          onKeyDown={(x) => {
            // The key says which way the tile goes, so it comes from the other side of the empty cell.
            const from = { ArrowLeft: e % 4 < 3 ? e + 1 : -1, ArrowRight: e % 4 ? e - 1 : -1, ArrowUp: e + 4, ArrowDown: e - 4 }[x.key];
            if (from === undefined) return;
            x.preventDefault();
            go(from);
          }}
        >
          {b.map((t, i) => (
            <button key={i} type="button" aria-label={t ? `Tile ${t}` : "The empty cell"} data-dark={dark(i) || undefined} data-free={free(b, i) || undefined} data-empty={!t || undefined} data-wrong={(t && t !== HOME[i]) || undefined} onClick={() => go(i)}>
              {t || ""}
            </button>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{home ? `In order, after ${count(m, "move")}.` : !m ? "Press a tile beside the empty cell." : e === 15 ? `The empty cell is home, after ${count(m, "move")}, an even number.` : `${count(m, "move")}. The empty cell is on ${dark(e) ? "a dark" : "a light"} cell.`}</p>
          <p>
            {m > 0 && `It began on a dark cell, so the number of moves is ${odd(m)}. `}
            {home ? "Nothing here was forbidden: to move three tiles round is even." : `${wrong} ${wrong === 1 ? "tile is" : "tiles are"} in a wrong place.`}
          </p>
          <p>
            To put all sixteen things in order takes an <b>{odd(away(b))}</b> number of exchanges. {e === 15 && away(b) % 2 ? "But moves that bring the empty cell home again are always even in number." : e === 15 ? (home ? "" : "The colours do not forbid it.") : `From here the empty cell comes home in an ${odd(dark(e) ? 0 : 1)} number of moves.`}
          </p>
          <p className="hands__acts">
            <button type="button" className="btn" onClick={() => begin(which)}>
              Begin again
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
