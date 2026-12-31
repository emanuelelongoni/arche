"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Act, Said } from "../ana-shared/plot";
import { dec } from "../numbers";
import { LAMPS, windows } from "./near";

const ROW = 32;

/** A lamp that never settles, seen through a window of a fixed length. */
export default function Lamp() {
  const [which, setWhich] = useState(1);
  const [own, setOwn] = useState([1, 1, 0, 1, 0, 0, 0, 0]);
  const [length, setLength] = useState(8);
  const [from, setFrom] = useState(3);
  const lamp = (n: number) => LAMPS[which][1](n, own);
  const seen = Array.from({ length }, (_, i) => lamp(from + i)).reduce((s, v) => s + v, 0) / length;
  const { low, high } = windows(lamp, length, 4096), exact = (v: number) => Math.abs(1000 * v - Math.round(1000 * v)) < 1e-9;
  return (
    <>
      <p>
        The window is <Scrub value={length} min={1} max={64} px={10} label="The length of the window" on={setLength} /> seconds long and begins at second <Scrub value={from + 1} min={1} max={193} px={5} label="The first second of the window" on={(v) => setFrom(v - 1)} />.
      </p>
      <Choose names={LAMPS.map((l) => l[0])} at={which} on={setWhich} label="The lamp" />
      {which === 2 && (
        <p className="hands__acts">
          {own.map((v, i) => (
            <button key={i} type="button" className="drill__link" aria-pressed={v === 1} aria-label={`Second ${i + 1}`} onClick={() => setOwn(own.map((w, j) => (j === i ? 1 - w : w)))}>
              {v ? "on" : "off"}
            </button>
          ))}
        </p>
      )}
      <div className="duo">
        <svg viewBox="0 0 460 262" className="art art--square" role="img" aria-label={`In the window the lamp is on for ${Math.round(seen * length)} of ${length} seconds.`}>
          {Array.from({ length: 256 }, (_, n) => {
            const [x, y] = [6 + 14 * (n % ROW), 6 + 32 * Math.floor(n / ROW)];
            const inside = n >= from && n < from + length;
            return (
              <g key={n}>
                <rect className={lamp(n) ? "rl-wash" : "rl-dot--ink"} x={x} y={y} width="12.6" height="18" />
                {inside && <rect className="rl-dot--b" x={x} y={y + 20} width="14" height="4" />}
              </g>
            );
          })}
        </svg>
        <Said tall="14em">
          <p className="big">In the window it is on for {Math.round(seen * length)} of {length} seconds. This is {exact(seen) ? "" : "about "}{dec(100 * seen, 1)} per cent.</p>
          <p>
            You can move the window to the first 193 places. The computer has tried the first 4096 places. In these windows it is on for at least {Math.round(low * length)} and at most {Math.round(high * length)} of {length} seconds. This is {exact(low) ? "" : "about "}{dec(100 * low, 1)} and {exact(high) ? "" : "about "}{dec(100 * high, 1)} per cent.
          </p>
          <p>{high - low < 1e-9 ? "All windows of this length see the same share. So the promises leave no choice." : which === 1 ? "Does a longer window bring the two numbers nearer to each other?" : "Which lengths of the window make the two numbers equal?"}</p>
          <p className="hands__acts">
            <Act on={() => setLength(2 * length)} off={length > 32}>
              Twice as long
            </Act>
          </p>
        </Said>
      </div>
    </>
  );
}
