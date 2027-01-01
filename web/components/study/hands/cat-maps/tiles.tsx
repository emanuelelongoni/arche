"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { NEXT, reached, slide, type Frame } from "./moves";
import "./tiles.css";

const STARTS: { name: string; f: Frame }[] = [
  { name: "1, 2, 3", f: [1, 2, 3, 0] },
  { name: "with 1 and 2 exchanged", f: [2, 1, 3, 0] },
];

/** The frame with three tiles, to be moved by hand. The page keeps a list of the ways in which the tiles have lain. */
export default function Tiles() {
  const [{ s, f, seen }, set] = useState({ s: 0, f: STARTS[0].f, seen: [STARTS[0].f] });
  const has = (all: Frame[], g: Frame) => all.some((x) => x.join() === g.join());
  const all = reached(STARTS[s].f).sort((x, y) => x.indexOf(0) - y.indexOf(0) || x.join().localeCompare(y.join()));
  const start = (i: number) => set({ s: i, f: STARTS[i].f, seen: [STARTS[i].f] });
  const press = (c: number) => {
    const g = slide(f, c);
    if (g) set({ s, f: g, seen: has(seen, g) ? seen : [...seen, g] });
  };
  const home = f[3] === 0;
  const same = f.join() === STARTS[s].f.join();
  const atHome = seen.filter((g) => !g[3]).length;
  return (
    <>
      <p>Press a tile beside the empty cell, and it slides there.</p>
      <Choose names={STARTS.map((x) => x.name)} at={s} on={start} label="How the tiles lie at the beginning" />
      <div className="duo duo--even">
        <div>
          <div className="tiles">
            {f.map((v, c) =>
              v ? (
                <button key={c} type="button" aria-label={`Tile ${v}`} disabled={!NEXT[f.indexOf(0)].includes(c)} onClick={() => press(c)}>
                  {v}
                </button>
              ) : (
                <span key={c} />
              ),
            )}
          </div>
          <div className="found" aria-hidden="true">
            {all.map((g) => (
              <div key={g.join()} data-now={g.join() === f.join() || undefined}>
                {g.map((v, i) => (
                  <span key={i} data-tile={(v && has(seen, g)) || undefined}>
                    {v && has(seen, g) ? v : ""}
                  </span>
                ))}
              </div>
            ))}
          </div>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">{home ? (same ? "Everything is as it was." : "The empty cell is back, and the tiles are not.") : "The empty cell is away from home."}</p>
          <p>
            {home
              ? same
                ? seen.length > 1
                  ? "This is the arrow that does nothing."
                  : "Send the empty cell once round the frame."
                : "This is a symmetry of the place: one of the arrows that lead from it to itself."
              : "What you have done is an arrow from one place to another. It has no square: you cannot do the same again from here."}
          </p>
          <p>
            You have found {seen.length} of the 12 arrows that begin at the lower right place, and {atHome} of the 3 that also end there.
          </p>
          {seen.length === 12 && <p>There are no more. The tiles can be laid into the frame in 24 ways, and from the other beginning one reaches the other twelve.</p>}
        </div>
      </div>
    </>
  );
}
