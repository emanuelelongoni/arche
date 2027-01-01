"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { count } from "../set-maps/words";
import { upTo } from "./counting";
import "./sweets.css";

type Bag = { r: number; b: number; blue?: number };
const START: Bag[] = [{ r: 3, b: 1 }];
const x = (b: number) => 40 + b * 21;
const y = (r: number) => 40 + (3 - r) * 58;

/** The child eats, the aunt puts in. The reader plays both, and tries to make the game last. */
export default function Sweets() {
  const [{ way, put }, set] = useState({ way: START, put: 6 });
  const { r, b, blue = 0 } = way.at(-1)!;
  const before = way.at(-2);
  const moves = way.length - 1 + way.reduce((s, w) => s + (w.blue ? w.blue - 1 : 0), 0);
  const go = (bag: Bag) => set({ way: [...way, bag], put });
  const bag = (w: Bag) => `(${w.r}, ${w.b})`;
  return (
    <>
      <p>You are the child and the aunt. Try to make the game last.</p>
      <svg viewBox="0 0 880 250" className="art sweets" role="img" aria-label={`The way of the bag: ${way.map(bag).join(", ")}`}>
        {upTo(4).map((i) => (
          <g key={i}>
            <path className="axis" d={`M${x(0)} ${y(i)}H${x(39)}`} />
            <text x={14} y={y(i) + 6}>
              {i}
            </text>
          </g>
        ))}
        {upTo(8).map((i) => (
          <text key={i} x={x(i * 5)} y={y(0) + 32}>
            {i * 5}
          </text>
        ))}
        <path className="trail" d={way.map((w, i) => `${i ? "L" : "M"}${x(w.b)} ${y(w.r)}`).join("")} />
        {way.map((w, i) => (
          <circle key={i} cx={x(w.b)} cy={y(w.r)} r={i === way.length - 1 ? 10 : 4} className="spot" />
        ))}
      </svg>
      <p className="lab">Across: blue sweets. Up: red ones.</p>
      <p>
        When a red one is eaten, the aunt puts in <Scrub value={put} min={0} max={12} label="Blue sweets for a red one" on={(v) => set({ way, put: v })} /> blue. (She could take a million, but this picture ends at 39.)
      </p>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" disabled={!r} onClick={() => go({ r: r - 1, b: b + put })}>
          Eat a red one
        </button>
        <button type="button" className="btn" disabled={!b} onClick={() => go({ r, b: b - 1, blue: 1 })}>
          Eat a blue one
        </button>
        <button type="button" className="btn" disabled={b < 2} onClick={() => go({ r, b: 0, blue: b })}>
          Eat all the blue ones
        </button>
        <button type="button" className="btn" disabled={!before} onClick={() => set({ way: START, put })}>
          Begin again
        </button>
      </p>
      <div className="duo__say" style={{ "--say": "9em" } as React.CSSProperties} aria-live="polite">
        <p className="big">{r + b === 0 ? `The bag is empty after ${count(moves, "move")}.` : r ? `${count(moves, "move")} so far, and nobody can say how many are still to come.` : `Now the end can be foretold: ${count(b, "move")} more.`}</p>
        <p>
          {before && (before.r > r ? `${bag({ r, b })} lies below ${bag(before)}, since there is one red sweet less${b > before.b ? ", though the bag is fuller than before" : ""}.` : `${bag({ r, b })} lies below ${bag(before)}: as many red ones, and ${blue > 1 ? "no blue ones" : "one blue one less"}.`)}{" "}
          {r + b === 0 ? "You could have made it last longer, by as many moves as you like, but not for ever." : r ? `It depends on what the aunt will do ${r === 1 ? "when the last red one is eaten" : `at the ${r} red ones that are left`}.` : "The aunt has nothing more to say."}
        </p>
      </div>
    </>
  );
}
