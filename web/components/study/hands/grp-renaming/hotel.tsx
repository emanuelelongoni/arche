"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { END, has, left, START, type Pairs } from "./pairs";
import "./renaming.css";

const LAST = 6;
const FROM: [string, Pairs, number][] = [
  ["The hotel", { some: [0, 1, 2, 3], tail: true }, 1],
  ["Two steps", { some: [0, 1, 2, 3], tail: true }, 2],
  ["Only three pairs", { some: [0, 1, 2], tail: false }, 1],
];
const KS = Array.from({ length: LAST - START + 1 }, (_, i) => START + i);
const x = (room: number) => 27 + 24 * (room - 2 * START);
const bow = (k: number, y: number, up: number) => `M${x(2 * k)} ${y}Q${x(2 * k) + 12} ${y - 30 * up} ${x(2 * k + 1)} ${y}`;
const word = (n: number) => ["no pair", "one pair", "two pairs", "three pairs", "four pairs", "five pairs", "six pairs"][n] ?? `${n} pairs`;

/** An endless hotel. The reader says which pairs of guests change places and how far the action is moved on. */
export default function Hotel() {
  const [a, set] = useState(FROM[0][1]);
  const [step, move] = useState(1);
  const rest = left(a, step);
  const odd = rest.length % 2 === 1;
  const at = FROM.findIndex(([, b, s]) => s === step && b.tail === a.tail && b.some.join() === a.some.join());
  const flip = (k: number) => (k >= END ? set({ ...a, tail: !a.tail }) : set({ ...a, some: a.some.includes(k) ? a.some.filter((j) => j !== k) : [...a.some, k].sort((p, q) => p - q) }));
  return (
    <>
      <Choose names={FROM.map((f) => f[0])} at={at} on={(i) => (set(FROM[i][1]), move(FROM[i][2]))} label="Begin with" />
      <div className="hotel">
        <svg viewBox="0 0 470 208" className="art renames" role="group" aria-label="Rooms of an endless hotel; touch a pair to let its guests change places">
          {KS.map((k) => {
            const [one, two] = [has(a, k), has(a, k - step)];
            return (
              <g key={k}>
                <g className="pick" role="checkbox" aria-checked={one} aria-label={k >= END ? "All pairs from room 8 on" : `Rooms ${2 * k} and ${2 * k + 1}`} tabIndex={k > END ? -1 : 0} onClick={() => flip(k)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), flip(k))}>
                  <rect x={x(2 * k) - 12} y={6} width={48} height={72} rx={10} fill="transparent" className="hit" />
                  {one ? <path d={bow(k, 52, 1)} className={two ? "arc arc--gone" : "arc"} /> : <circle cx={x(2 * k) + 12} cy={34} r={2} className="place" />}
                </g>
                {two && <path d={bow(k, 92, -1)} className={one ? "arc arc--gone" : "arc"} />}
                {rest.includes(k) && <path d={bow(k, 180, 1)} className="swap" />}
                {[0, 1].map((i) => (
                  <g key={i}>
                    <text x={x(2 * k + i)} y={77} style={{ fontSize: 14.5 }}>
                      {String(2 * k + i).replace("-", "−")}
                    </text>
                    <circle cx={x(2 * k + i)} cy={184} r={4} className={rest.includes(k) ? "place place--left" : "place"} />
                  </g>
                ))}
              </g>
            );
          })}
          <text x={x(2 * LAST + 1) + 22} y={77} style={{ fontSize: 14.5 }}>…</text>
        </svg>
        <p>
          Touch a pair to let its guests change places. The pairs from room 8 on go together. The second action is the first one, moved on by <Scrub value={step} min={1} max={3} label="Step, in pairs of rooms" on={move} /> {step === 1 ? "pair" : "pairs"} of rooms.
        </p>
        <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
          <p>
            After both actions, {word(rest.length)} {rest.length === 1 ? "has" : "have"} changed places{rest.length ? "" : ": nothing has happened"}. This is an {odd ? "odd" : "even"} number.
          </p>
          <p>{a.tail ? (odd ? "So a permutation that should be odd is the product of an action and of its own copy. No sign can bear this." : "Here a sign would be in no trouble. Change the step.") : "The first action moves only finitely many guests. Then its copy moves just as many, and what is left is always even."}</p>
        </div>
      </div>
    </>
  );
}
