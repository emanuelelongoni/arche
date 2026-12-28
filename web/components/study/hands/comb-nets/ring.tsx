"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { Board, letter, list, onRing, times } from "./board";
import { along, fresh, slide, type Line, type Tiles } from "./nets";

const RING: Line[] = [0, 1, 2, 3, 4, 5].map((i) => [i, (i + 1) % 6]);
const AT = onRing(6);
const KINDS: { name: string; extra: Line[]; small?: number[] }[] = [
  { name: "the ring alone", extra: [] },
  { name: "a line from 0 to 2", extra: [[0, 2]], small: [0, 1, 2, 0] },
  { name: "a line from 0 to 3", extra: [[0, 3]], small: [0, 1, 2, 3, 0] },
];
const START = { tiles: fresh(6, 0), moves: 0 };

function say(tiles: Tiles, moves: number, plain: boolean) {
  const off = tiles.flatMap((t, s) => (t >= 0 && t !== s ? [t] : [])).sort();
  if (!moves) return { big: "Press a tile beside the hole.", more: "It slides into the hole." };
  if (tiles[0] >= 0) {
    const read = [0, 1, 2, 3, 4, 5].map((i) => tiles[i]).filter((t) => t >= 0).map((t) => letter(t));
    return { big: `${times(moves, "move")}. The hole is not at home.`, more: plain ? `Clockwise from the top one reads ${read.join(", ")}.` : `Clockwise from the top: ${read.join(", ")}.` };
  }
  if (!off.length) return { big: "Everything is as it was.", more: `${times(moves, "move")}, and nothing has changed.` };
  if (off.join() === "1,2") return { big: "Only a and b have changed places.", more: `This took ${times(moves, "move")}.` };
  return { big: `${off.length === 5 ? "All five tiles have" : list(off.map((t) => letter(t))) + " have"} moved.`, more: `The hole is at home, after ${times(moves, "move")}.${off.length === 2 ? " All other tiles are where they were." : ""}` };
}

/** Five tiles on a ring of six places. With `show=line` the reader may draw one more line. */
export default function Ring({ show = "ring" }: { show?: "ring" | "line" }) {
  const [kind, choose] = useState(show === "line" ? 1 : 0);
  const [{ tiles, moves }, put] = useState(START);
  const { extra, small } = KINDS[kind];
  const walk = (w: number[]) => put({ tiles: along(tiles, w), moves: moves + w.length - 1 });
  const { big, more } = say(tiles, moves, show === "ring");
  const home = tiles[0] < 0;
  return (
    <>
      {show === "line" && (
        <Choose
          names={KINDS.map((k) => k.name)}
          at={kind}
          on={(i) => {
            choose(i);
            put(START);
          }}
          label="Which line is added"
        />
      )}
      <div className="duo">
        <Board at={AT} lines={[...RING, ...extra]} extra={extra} tiles={tiles} number={show === "line" ? String : undefined} lit={[1, 2]} move={(from) => put({ tiles: slide(tiles, from), moves: moves + 1 })} />
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "8.5em" } as React.CSSProperties}>
            <p className="lab">a and b shall change places</p>
            <p className="big">{big}</p>
            <p>{more}</p>
          </div>
          <p className="hands__acts">
            <button type="button" className="btn" disabled={!home} onClick={() => walk([0, 1, 2, 3, 4, 5, 0])}>
              Once round the ring
            </button>
            {small && (
              <button type="button" className="btn" disabled={!home} onClick={() => walk(small)}>
                Once round {small.join(", ")}
              </button>
            )}
            <button type="button" className="btn" disabled={!moves} onClick={() => put(START)}>
              Put all back
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
