"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub, signed } from "../kit";
import { mod, select, span } from "./classes";
import "./remainders.css";

const START: Record<number, number[]> = { 3: [4, 7, 12, 1, 9], 5: [3, 8, 1, 14, 6, 20, 5, 11, 2] };

/** Five integers of the reader's own, or nine, and three or five of them with a whole average. */
export default function Five() {
  const [p, setP] = useState(3);
  const [all, set] = useState(START);
  const v = all[p];
  const chosen = select(v.map((a) => mod(a, p)), p).sort((i, j) => i - j);
  const sum = chosen.reduce((s, i) => s + v[i], 0);
  const words = p === 3 ? ["five", "three"] : ["nine", "five"];
  return (
    <>
      <Choose names={["three of five", "five of nine"]} at={p === 3 ? 0 : 1} on={(i) => setP(i ? 5 : 3)} label="How many" />
      <p>Change the {words[0]} numbers as you like. Can you prevent that {words[1]} of them have a whole average?</p>
      <div className="rm-picks">
        {span(v.length).map((i) => (
          <span key={i} data-in={chosen.includes(i) || undefined}>
            <Scrub value={v[i]} min={-30} max={30} label={`Number ${i + 1}`} on={(a) => set({ ...all, [p]: v.map((b, j) => (j === i ? a : b)) })} />
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "4.5em" } as CSSProperties}>
        <p className="big">
          The average of {chosen.map((i) => signed(v[i])).join(", ")} is {signed(sum / p)}.
        </p>
        <p>Their sum is {signed(sum)}.</p>
      </div>
    </>
  );
}
