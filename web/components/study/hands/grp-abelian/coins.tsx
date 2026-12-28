"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub, signed } from "../kit";
import { NAMES, TABLES, move, owner } from "./table";
import "./grp-abelian.css";

const SEATS = [
  [120, 92],
  [480, 92],
  [480, 328],
  [120, 328],
];

/** Four friends with coins. A tap on a friend is a move. */
export default function Coins() {
  const [{ table, coins }, begin] = useState({ table: 0, coins: 4 });
  const [way, turn] = useState<1 | -1>(1);
  const [past, go] = useState<number[][]>([]);
  const start = [coins, 0, 0, 0];
  const at = past.at(-1) ?? start;
  const { lines } = TABLES[table];
  const who = owner(at);
  const set = (t: number, c: number) => {
    begin({ table: t, coins: c });
    go([]);
  };
  const act = (i: number) => go([...past, move(at, lines, i, way)]);
  return (
    <>
      <div className="hands__acts">
        <Choose names={TABLES.map((t) => t.name)} at={table} on={(i) => set(i, coins)} label="Who knows whom" />
      </div>
      <div className="duo">
        <svg viewBox="0 0 600 430" className="art" role="group" aria-label={`Coins: ${NAMES.map((n, i) => `${n} ${signed(at[i])}`).join(", ")}`}>
          {lines.map(([a, b]) => (
            <path key={`${a}${b}`} d={`M${SEATS[a].join(" ")}L${SEATS[b].join(" ")}`} className="axis" />
          ))}
          {SEATS.map(([x, y], i) => (
            <g
              key={i}
              transform={`translate(${x} ${y})`}
              className="ab-seat"
              role="button"
              tabIndex={0}
              aria-label={`${NAMES[i]} ${way > 0 ? "gives one coin to each acquaintance" : "takes one coin from each acquaintance"}`}
              onClick={() => act(i)}
              onKeyDown={(e) => {
                if (e.key !== "Enter" && e.key !== " ") return;
                e.preventDefault();
                act(i);
              }}
            >
              <circle r={50} />
              <text y={12} className="ab-coins">
                {signed(at[i])}
              </text>
              <text y={y < 200 ? -62 : 84} className="cap">
                {NAMES[i]}
              </text>
            </g>
          ))}
        </svg>
        <div className="duo__say" style={{ "--say": "15em" } as CSSProperties}>
          <p>
            Anna begins with <Scrub value={coins} min={1} max={12} px={18} label="Anna's coins at the beginning" on={(c) => set(table, c)} /> {coins === 1 ? "coin" : "coins"}. Tap a friend, who then
          </p>
          <Choose names={["gives one to each", "takes one from each"]} at={way > 0 ? 0 : 1} on={(i) => turn(i ? -1 : 1)} label="What a tap does" />
          <p className="big" aria-live="polite">
            {past.length === 0 ? "No move yet." : who > 0 ? `${NAMES[who]} has them all.` : who === 0 ? "Anna has them all again." : `${past.length} ${past.length === 1 ? "move" : "moves"} so far.`}
          </p>
          <div className="hands__acts">
            <Choose names={["one move back", "from the beginning"]} at={-1} on={(i) => go(i ? [] : past.slice(0, -1))} label="Undo" />
          </div>
        </div>
      </div>
    </>
  );
}
