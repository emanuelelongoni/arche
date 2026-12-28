"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { dec } from "../numbers";
import { Board, n1 } from "../ana-plane/parts";
import { tidy } from "./collisions";
import "./observers.css";
import { FALLS, fromLift } from "./falls";

const LAST = 1.5;
const FILM = [0, 0.2, 0.4, 0.6, 0.8, 1];
const SAY = [
  "It is let go once more. Whenever the lift comes, the two rows of pictures are the same.",
  "At the hand the stone was pushed, and in front of the window it begins from rest. So this is not the same fall again. For the passenger it is the fall of a stone that is only let go.",
  "The later the lift comes, the farther the stone gets from it in one second. A passenger could read from this how long the stone has been falling. So the ship forbids this law, if the pull is the same at every place, at every time and at every speed.",
  "",
];

/** A way in metres. A small one is not told as none. */
const far = (s: number) => (s > 0 && s < 0.01 ? "less than 0.01" : dec(s));

/** A thing that falls, and a lift that passes it at the time t with its velocity. What does the passenger see? */
export default function Lift() {
  const [{ i, t }, set] = useState({ i: 0, t: 1 });
  const box = useRef<SVGSVGElement>(null);
  const f = FALLS[i];
  const down = (s: number) => n1(30 + (s / f.s(LAST)) * 250);
  // One scale for both rows, and the same one wherever the lift comes. For each of the four the way from the lift is longest at one end.
  const film = (s: number) => n1(30 + (s / Math.max(f.s(1), fromLift(f, LAST, 1))) * 250);
  const [hand, lift] = [f.s(1), fromLift(f, t, 1)];
  const go = (v: number) => set((s) => ({ ...s, t: tidy(v, 0.1, 0, LAST) }));
  const when = (y: number) => {
    let [lo, hi] = [0, LAST];
    for (let k = 0; k < 24; k++) down(f.s((lo + hi) / 2)) < y ? (lo = (lo + hi) / 2) : (hi = (lo + hi) / 2);
    return lo;
  };
  return (
    <>
      <p>On the left the whole fall. Pull the brown point: there the lift passes, with exactly the velocity that the falling thing has.</p>
      <Choose names={FALLS.map((x) => x.name)} at={i} on={(k) => set((s) => ({ ...s, i: k }))} label="What falls" />
      <Board
        h={320}
        box={box}
        label={`Pictures of the first second after the release, seen from the hand, and of the first second after the meeting, seen from the lift. The ways are ${far(hand)} and ${far(lift)} metres`}
        over={<Grip svg={box} x={70} y={down(f.s(t))} now={Math.round(t * 10) / 10} min={0} max={LAST} says={`after ${dec(t, 1)} seconds`} kind="b" label="The moment at which the lift passes" move={(_, y) => go(when(y))} nudge={(d, upright) => go(t + (upright ? -d : d) / 10)} />}
      >
        <path className="pl-line" d="M70 30V280" />
        {Array.from({ length: 16 }, (_, k) => (
          <circle key={k} className="pl-speck" cx={70} cy={down(f.s(k / 10))} r={2.5} />
        ))}
        <path className="obs-level" d={FILM.map((h) => `M170 ${film(f.s(h))}H440`).join("")} />
        {FILM.map((h) => (
          <g key={h}>
            <circle className="dot-a" cx={230} cy={film(f.s(h))} r={6} />
            <circle className="dot-b" cx={370} cy={film(fromLift(f, t, h))} r={6} />
          </g>
        ))}
        <text x={70} y={310}>the fall</text>
        <text x={230} y={310}>from the hand</text>
        <text x={370} y={310}>from the lift</text>
      </Board>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p>
          The lift passes after {dec(t, 1)} seconds, with {dec(f.v(t), 1)} metres per second. Compare the first second after the release, seen from the hand, with the first second after the meeting, seen from the lift:
        </p>
        <p className="big">
          {far(hand)} metres from the hand, {far(lift)} from the lift.
        </p>
        <p>
          {t === 0 && i !== 1
            ? "At the time 0 the lift stands still, so of course both see the same. Let it come later."
            : i === 3
              ? "For the passenger there is a wind from below, and it pushes the paper up. At the hand there was none. Something besides the pull is at work, and the argument with the lift says nothing here."
              : SAY[i]}
        </p>
      </div>
    </>
  );
}
