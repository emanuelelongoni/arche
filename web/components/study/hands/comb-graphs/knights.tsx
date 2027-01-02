"use client";

import { useState } from "react";
import { kept } from "../kit";
import { Tap, count, list } from "../grp-permutations/draw";
import { type Board, FIRST, ROUND, SECOND, START, colours, moved, near, onwards } from "./beads";
import { circle } from "./graph";
import "./net.css";

const store = kept({ past: [START] as Board[] });
const NAME: Record<string, string> = { w: "white", b: "black" };

/** The four knights, on the board and, further down, on the ring as well. They stay where the reader has put them. */
export default function Knights({ show = "board" }: { show?: "board" | "ring" }) {
  const { past } = store.use();
  const [held, hold] = useState<number | null>(null);
  const b = past.at(-1)!;
  const free = held && b[held] ? near(held).filter((c) => !b[c]) : [];
  const press = (c: number) => {
    if (free.includes(c)) {
      store.set({ past: [...past, moved(b, held!, c)] });
      hold(null);
    } else hold(b[c] && held !== c ? c : null);
  };
  const cell = (c: number) => (
    <>
      {b[c] ? <circle r={24} className={`net__${NAME[b[c]]} ${held === c ? "net__held" : ""}`} /> : free.includes(c) ? <circle r={11} className="net__free" /> : null}
    </>
  );
  const label = (c: number) => `Cell ${c}${b[c] ? `, a ${NAME[b[c]]} knight` : free.includes(c) ? ", the knight can go here" : ", empty"}`;
  const board = (
    <svg viewBox="0 0 300 300" className="art art--square rings" style={{ maxWidth: 300, marginInline: "auto" }} role="group" aria-label="The board">
      {[1, 2, 3, 4, 5, 6, 7, 8, 9].map((c) => {
        const [x, y] = [55 + 95 * ((c - 1) % 3), 55 + 95 * Math.floor((c - 1) / 3)];
        const square = (
          <>
            <rect x={-47} y={-47} width={94} height={94} className={`net__cell ${c % 2 ? "net__cell--dark" : ""}`} />
            <text x={-36} y={-29} className="small">{c}</text>
            {cell(c)}
          </>
        );
        return c === 5 ? (
          <g key={c} transform={`translate(${x} ${y})`}>{square}</g>
        ) : (
          <Tap key={c} x={x} y={y} r={40} label={label(c)} pressed={held === c} on={() => press(c)}>{square}</Tap>
        );
      })}
    </svg>
  );
  const seats = circle(8, 150, 150, 100);
  const out = circle(8, 150, 155, 137);
  const order = colours(b).split("").map((x) => NAME[x]);
  const on = (who: string) => list([1, 2, 3, 4, 6, 7, 8, 9].filter((c) => b[c] === who));
  const acts = (
    <p className="hands__acts">
      {show === "ring" && <button type="button" className="btn btn--primary" onClick={() => { hold(null); store.set({ past: [...past, ...onwards(b)] }); }}>All one place on</button>}
      {past.length > 1 && (
        <>
          <button type="button" className="btn" onClick={() => { hold(null); store.set({ past: past.slice(0, -1) }); }}>One move back</button>
          <button type="button" className="btn" onClick={() => { hold(null); store.set({ past: [START] }); }}>Begin again</button>
        </>
      )}
    </p>
  );
  const done = FIRST(b) ? "White stands below and black above: the first aim." : SECOND(b) ? "Equal colours stand in opposite corners: the second aim." : "";
  const how = held ? (free.length ? `This knight can go to ${free.join(" or ")}. Press the cell.` : "This knight cannot move: both its cells are taken.") : "Press a knight, and then an empty cell to which it can go.";
  return show === "board" ? (
    <div className="duo">
      {board}
      <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
        <p className="big">{done || (past.length === 1 ? "The beginning." : `${count(past.length - 1, "move")}.`)}</p>
        <p>
          {done && `After ${count(past.length - 1, "move")}. `}White stands on {on("w")}, black on {on("b")}.
        </p>
        <p>{how}</p>
        {acts}
      </div>
    </div>
  ) : (
    <>
      <p>The knights stand where you left them. Move them on the board or on the ring: it is the same move.</p>
      <div className="duo duo--even">
        {board}
        <svg viewBox="0 0 300 300" className="art art--square rings" style={{ maxWidth: 300, marginInline: "auto" }} role="group" aria-label="The ring">
          <circle cx={150} cy={150} r={100} className="pway" />
          {ROUND.map((c, i) => (
            <Tap key={c} x={seats[i][0]} y={seats[i][1]} r={34} label={label(c)} pressed={held === c} on={() => press(c)}>
              {!b[c] && !free.includes(c) && <circle r={6} className="dot-a" />}
              {cell(c)}
            </Tap>
          ))}
          {ROUND.map((c, i) => (
            <text key={c} x={out[i][0]} y={out[i][1]} className="small">{c}</text>
          ))}
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p className="big">Around the ring: {order.join(", ")}.</p>
        <p>
          {past.length > 1 ? `This was so at the beginning, and ${past.length === 2 ? "one move has" : `${past.length - 1} moves have`} not changed it. ` : ""}
          {done} {held ? how : ""}
        </p>
        {acts}
      </div>
    </>
  );
}
