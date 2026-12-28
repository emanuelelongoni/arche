"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { Board, letter, list, times } from "./board";
import { INF, MAPS, at, cross, rounds, through, written } from "./hours";
import { cycles, fresh, slide, theta, type Tiles } from "./nets";
import { places } from "./rounds";
import "./nets.css";

const NET = theta(1, 2, 2);
const AT = places([1, 2, 2]);
/** The point that belongs to each place of the net, and the place for each point. The hole's place has none. */
const POINT = [-1, 2, INF, 0, 1, 4, 3];
const PLACE = [3, 4, 1, 6, 5, 2];
const sign = (z: number) => (z === INF ? "∞" : `${z}`);
const START = { tiles: fresh(7, 0), moves: 0 };
/** Beside the numbers of the places there is room to the right of the middle way and outside of the others. */
const beside = (s: number): [number, number] => [AT[s][0] + ([1, 3, 4].includes(s) ? 40 : s === 2 ? -40 : 40), AT[s][1]];

function Free() {
  const [{ tiles, moves }, put] = useState(START);
  const off = cycles(START.tiles, tiles).flat();
  const home = tiles[0] < 0;
  return (
    <div className="duo">
      <Board at={AT} lines={NET.lines} tiles={tiles} box={[460, 430]} move={(from) => put({ tiles: slide(tiles, from), moves: moves + 1 })} />
      <div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
          <p className="lab">two tiles shall change places, and four shall stay</p>
          <p className="big">{!moves ? "Press a tile beside the hole." : !home ? `${times(moves, "move")}. The hole is not at home.` : off.length ? `${off.length === 6 ? "All six" : off.length} tiles out of place.` : "Everything is as it was."}</p>
          <p>{!moves ? "Choose any two tiles you like." : home && off.length ? `The hole is at home. ${off.length === 6 ? "No tile" : `Only ${list([1, 2, 3, 4, 5, 6].filter((s) => !off.includes(s)).map((s) => letter(s)))}`} ${off.length === 5 ? "is" : off.length === 6 ? "is" : "are"} where it was${off.length < 5 ? " before" : ""}.`.replace(/are where it was before/, "are where they were") : ""}</p>
        </div>
        <p className="hands__acts">
          <button type="button" className="btn" disabled={!moves} onClick={() => put(START)}>
            Put all back
          </button>
        </p>
      </div>
    </div>
  );
}

/** The tiles a, b, c begin on ∞, 0, 1 and are sent where the reader wants them. */
function Three() {
  const [to, send] = useState([INF, 1, 0]);
  const map = through(to[0], to[1], to[2]);
  const from = [INF, 0, 1, 2, 3, 4];
  const now = from.map((z) => at(map, z));
  const tiles: Tiles = Array(7).fill(-1);
  now.forEach((z, i) => (tiles[PLACE[z]] = i + 1));
  const way = rounds(map);
  const { over, under } = written(map);
  const choose = (i: number, z: number) =>
    send((old) => {
      const j = old.indexOf(z);
      return old.map((v, k) => (k === i ? z : k === j ? old[i] : v));
    });
  return (
    <div className="duo">
      <Board at={AT} lines={NET.lines} tiles={tiles} box={[460, 430]} number={(s) => (s ? sign(POINT[s]) : "")} out={beside} lit={[4, 5, 6]} />
      <div>
        {["a", "b", "c"].map((t, i) => (
          <div key={t} className="send">
            <span>
              <i>{t}</i>, from {sign(from[i])}, to
            </span>
            <Choose names={from.map(sign)} at={from.indexOf(to[i])} on={(k) => choose(i, from[k])} label={`Where ${t} goes`} />
          </div>
        ))}
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">d, e and f have no choice.</p>
          <p>
            They come from 2, 3 and 4 and lie on {list(now.slice(3).map(sign))}. The map is <span className="map">z ↦ {under ? <span className="quot"><span>{over}</span><span>{under}</span></span> : over}</span>.
          </p>
          <p>
            {way.length ? `Rounds: ${way.join(", ")}.` : "The hole need not move at all."} The cross-ratio of a, b, c, d was 2, and it is {cross(now[0], now[1], now[2], now[3])}.
          </p>
        </div>
      </div>
    </div>
  );
}

/** The net with three ways of 1, 2 and 2 places. `count` is there for the test: all the maps. */
export default function Seven({ show = "free" }: { show?: "free" | "three" }) {
  return show === "three" ? <Three /> : <Free />;
}
export const count = MAPS.length;
