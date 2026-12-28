"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { MOVES, drive, exactly, undone, type Pose } from "./steps";
import "./own-robot.css";

const GIVEN = [
  { name: "The four moves", moves: [0, 1, 2, 3] },
  { name: "The other way round", moves: [1, 0, 3, 2] },
  { name: "Taken back properly", moves: [0, 1, 3, 2] },
];
const MOST = 16;
/** The robot looks up at the beginning. */
const place = ({ x, y }: Pose, s: number, [ox, oy]: number[]) => [230 - (y - oy) * s, 200 - (x - ox) * s];

function Robot({ at, s, o, pale }: { at: Pose; s: number; o: number[]; pale?: boolean }) {
  const [x, y] = place(at, s, o);
  return (
    <g transform={`translate(${x} ${y}) rotate(${(-at.at * 180) / Math.PI})`} className={pale ? "robot robot--pale" : "robot"}>
      <rect x={-15} y={-20} width={30} height={40} rx={6} />
      <path d="M-7 -6L0 -14L7 -6" />
    </g>
  );
}

/** The robot with the reader's own list of moves. */
export default function OwnRobot() {
  const [moves, setMoves] = useState([0, 1, 2, 3]);
  const [h, setH] = useState(0.6);
  const way = drive(moves, h);
  const end = way[way.length - 1];
  const four = [...moves, ...moves, ...moves, ...moves];
  const half = drive(four, h / 2).at(-1)!;
  const [old, oldHalf] = [exactly(moves), exactly(four)];
  const xs = way.map((w) => w.x);
  const ys = way.map((w) => w.y);
  const o = [(Math.min(...xs) + Math.max(...xs)) / 2, (Math.min(...ys) + Math.max(...ys)) / 2];
  const s = Math.min(420, 260 / Math.max(0.1, Math.max(...xs) - Math.min(...xs)), 330 / Math.max(0.1, Math.max(...ys) - Math.min(...ys)));
  const size = (v: number) => (Math.abs(v) < 5e-4 ? "less than 0.0005" : dec(Math.abs(v), 3));
  const turned = ((end.at * 180) / Math.PI) % 360;
  const side = (v: number, none: boolean) => (none ? "not to the side" : `${size(v)} to the ${v < 0 ? "right" : "left"}`);
  const ahead = (v: number, none: boolean) => (none ? "not ahead" : `${size(v)} ${v < 0 ? "back" : "ahead"}`);
  const home = old.x && old.y;
  const balanced = [0, 1].every((m) => moves.filter((x) => x === m).length === moves.filter((x) => x === m + 2).length);
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String(g.moves) === String(moves))} on={(i) => setMoves(GIVEN[i].moves)} label="Lists to begin with" />
      <p>
        Every move has the size <i>h</i> = <Scrub value={h} min={0.05} max={1.5} step={0.05} px={8} show={(v) => dec(v)} label="Size of each move" on={(v) => setH(Math.round(v * 100) / 100)} />. Press a move to add it to the list.
      </p>
      <p className="hands__acts">
        {MOVES.map((m, i) => (
          <button key={m} type="button" className="drill__link" disabled={moves.length >= MOST} onClick={() => setMoves([...moves, i])}>
            {m}
          </button>
        ))}
        <button type="button" className="drill__link" disabled={!moves.length} onClick={() => setMoves(moves.slice(0, -1))}>
          remove the last one
        </button>
      </p>
      <div className="duo">
        <svg viewBox="0 0 460 400" className="art art--square" role="img" aria-label="The way of the robot">
          <path className="guide" d={`M${way.map((w) => place(w, s, o).join(" ")).join("L")}`} style={{ stroke: "var(--ink-3)" }} />
          {way.slice(0, -1).map((w, i) => (
            <Robot key={i} at={w} s={s} o={o} pale />
          ))}
          <Robot at={end} s={s} o={o} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="lab">{moves.length ? moves.map((m) => MOVES[m]).join(", ") : "No moves yet"}</p>
          <p className="big">{!moves.length ? "It has not moved." : home && old.at ? "Everything is taken back." : `${side(end.y, old.y)}, ${ahead(end.x, old.x)}.`.replace(/^./, (c) => c.toUpperCase())}</p>
          <p>
            {old.at ? "It looks in its old direction." : `It has turned by ${Math.abs(turned) < 0.05 ? "less than 0.1" : dec(Math.abs(turned), 1)}° to the ${turned > 0 ? "left" : "right"}.`}{" "}
            {undone(moves) && "What was done last was taken back first."}
          </p>
          {balanced && !home && (
            <p>
              Now halve the moves and go through the list four times. That takes twice as long and leads to: {side(half.y, oldHalf.y)}, {ahead(half.x, oldHalf.x)}.
            </p>
          )}
        </div>
      </div>
    </>
  );
}
