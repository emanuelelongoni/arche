"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { after, back, type Motion } from "./motions";
import "./portrait.css";

const at = (r: number, a: number) => `${(150 + r * Math.sin(a)).toFixed(2)} ${(150 - r * Math.cos(a)).toFixed(2)}`;
const ring = (r: number, n: number, a: number) => `M${Array.from({ length: n }, (_, k) => at(r, a + (2 * Math.PI * k) / n)).join("L")}Z`;
const SAY = ["leaves the square where it is", "is an eighth of a turn", "is a quarter turn", "is three eighths of a turn", "is the half turn", "is five eighths of a turn", "is a turn by three quarters", "is seven eighths of a turn"];

/** A motion of the octagon carries the four mirrors of the square to one another. */
export default function Octagon() {
  const [k, turn] = useState(1);
  const [over, flip] = useState(false);
  const h: Motion = [over ? -1 : 1, k];
  // The mirror number m of the octagon is x -> m - x. The square has the corners 0, 2, 4, 6, so the diagonals are 0 and 4.
  const goesTo = (m: number) => after(after(h, [-1, m], 8), back(h, 8), 8)[1];
  const swaps = k % 2 === 1;
  const same = k % 4 === 0 && !over;
  return (
    <div className="duo">
      <svg viewBox="0 0 300 300" className="art art--square portrait" role="img" aria-label={`The square, its image under the chosen motion, and its four mirrors. ${swaps ? "The two kinds of mirrors are exchanged" : "Each kind of mirror stays among itself"}`}>
        <path d={ring(112, 8, 0)} className="side side--pale" />
        <path d={ring(112, 4, 0)} className="side" />
        {swaps && <path d={ring(112, 4, Math.PI / 4)} className="side side--new" />}
        {[0, 2, 4, 6].map((m) => (
          <path key={m} d={`M${at(140, (m * Math.PI) / 8)}L${at(-140, (m * Math.PI) / 8)}`} className={m % 4 === 0 ? "glass" : "glass glass--two"} />
        ))}
        {[0, 2, 4, 6].map((m, i) => (
          <text key={m} x={at(128, (m * Math.PI) / 8 + 0.12).split(" ")[0]} y={Number(at(128, (m * Math.PI) / 8 + 0.12).split(" ")[1]) + 6}>
            {"abcd"[i]}
          </text>
        ))}
      </svg>
      <div>
        <p>
          The motion <i>h</i>: {over ? "reflect in the mirror a, then turn" : "turn"} by <Scrub value={k} min={0} max={7} label="Eighths of a turn" on={turn} /> eighths.
        </p>
        <p className="hands__acts">
          <button type="button" className="btn" aria-pressed={over} onClick={() => flip(!over)}>
            {over ? "Without reflecting" : "Reflect first"}
          </button>
        </p>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p>{over ? (swaps ? "It does not carry the square to itself." : "It is a reflection of the square.") : `It ${SAY[k]}${swaps ? ", and does not carry the square to itself" : ""}.`}</p>
          <p>
            The mirrors go to mirrors: {[0, 2, 4, 6].map((m, i) => `${"abcd"[i]} to ${"abcd"[goesTo(m) / 2]}`).join(", ")}. The quarter turn becomes {over ? "its inverse" : "itself"}.
          </p>
          <p>{swaps ? "So the group of the square is carried to itself, and the reflections in the diagonals are exchanged with the reflections in the lines through the middles of opposite sides." : same ? "Every element of the group stays where it is. Doing nothing and the half turn give the same conjugation." : "This is a conjugation by a motion of the square. Diagonals stay diagonals."}</p>
        </div>
      </div>
    </div>
  );
}
