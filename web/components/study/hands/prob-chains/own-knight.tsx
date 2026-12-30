"use client";

import { useState } from "react";
import { Dial } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { board, point, step, walk } from "./chains";
import "./chains.css";

const NEXT = { knight: board("knight"), king: board("king") }, P = { knight: walk(NEXT.knight), king: walk(NEXT.king) };
const name = (s: number) => "abcdefgh"[s % 8] + (8 - Math.floor(s / 8));
/** A piece that moves at random: the chances now, or the average share of the time so far. */
export default function OwnKnight() {
  const [piece, take] = useState<"knight" | "king">("knight");
  const [t, wait] = useState(1);
  const [start, set] = useState(56);
  const [mean, show] = useState(0);
  let now = point(64, start), sum = now;
  for (let i = 0; i < t; i++) { now = step(P[piece], now); sum = sum.map((x, j) => x + now[j]); }
  const v = mean ? sum.map((x) => x / (t + 1)) : now, all = NEXT[piece].reduce((s, n) => s + n.length, 0), pi = NEXT[piece][start].length / all, top = Math.max(...v);
  return (
    <>
      <div className="ch-do"><Choose names={["knight", "king"]} at={piece === "king" ? 1 : 0} on={(i) => take(i ? "king" : "knight")} label="Piece" />
      <Choose names={["chances at this moment", "average share so far"]} at={mean} on={show} label="What is shown" /></div>
      <svg viewBox="0 0 330 330" className="art ch-small" role="group" aria-label="Chessboard. Choose the square where the piece begins.">
        {v.map((x, s) => (
          <g key={s} transform={`translate(${5 + 40 * (s % 8)} ${5 + 40 * Math.floor(s / 8)})`}>
            <rect width={39} height={39} className="ch-soft" fillOpacity={(s % 8 + Math.floor(s / 8)) % 2 ? 0.8 : 0.35} />
            <rect width={39} height={39} className="ch-fa" fillOpacity={(top ? 0.9 * x / top : 0).toFixed(3)} />
            {s === start && <circle className="ch-b" cx={19.5} cy={19.5} r={12} />}
            <rect width={39} height={39} className="ch-hit" role="button" tabIndex={0} aria-label={`begin at ${name(s)}`} aria-pressed={s === start} onClick={() => set(s)} onKeyDown={(e) => { if (e.key === "Enter" || e.key === " ") { e.preventDefault(); set(s); } }} />
          </g>
        ))}
      </svg>
      <Dial id="ch-knight-t" label={`After ${t} ${t === 1 ? "move" : "moves"}.`} value={t} min={0} max={300} on={wait} says={`${t} moves`} />
      <p aria-live="polite">The {piece} begins at {name(start)}. {mean ? "The average share of the time spent there so far" : "The chance to be there now"} is {dec(v[start], 4)}. The square has {NEXT[piece][start].length} of all {all} moves, a share of {dec(pi, 4)}.</p>
    </>
  );
}
