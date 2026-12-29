"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { DUSTS, left, part } from "./dusts";
import "./length.css";

const [L, S, MOST] = [30, 900, 12];

/** The reader goes into a stick, left or right, and it is drawn as long as the first one. */
export default function IntoTheDust() {
  const [i, setI] = useState(0);
  const [way, set] = useState<("L" | "R")[]>([]);
  const dust = DUSTS[i];
  const n = way.length;
  const [now, cut] = [part(dust, n), dust.cut(n + 1) / dust.stick(n)];
  const long = dust.stick(n);
  return (
    <>
      <p>Go into one of the two sticks that the next cut leaves, again and again. Each stick is drawn as long as the first one.</p>
      <Choose names={DUSTS.map((d) => d.name)} at={i} on={(k) => (setI(k), set([]))} label="The dust" />
      <svg viewBox="0 0 960 240" className="art" role="img" aria-label={`A stick after ${n} steps, and what five more steps leave of it`}>
        {[0, 1, 2, 3, 4, 5].map((k) =>
          left(dust, n, k).map(([a, b], j) => <rect key={`${k},${j}`} className="stick" x={L + a * S} width={Math.max(0.6, (b - a) * S)} y={14 + k * 38} height={22} />),
        )}
      </svg>
      <p className="hands__acts">
        <button type="button" className="drill__link" disabled={n === MOST} onClick={() => set([...way, "L"])}>Into the left stick</button>
        <button type="button" className="drill__link" disabled={n === MOST} onClick={() => set([...way, "R"])}>Into the right stick</button>
        <button type="button" className="drill__link" disabled={!n} onClick={() => set(way.slice(0, -1))}>Back out</button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p>
          After {n} {n === 1 ? "step" : "steps"}{n > 0 && ` (${way.join(" ")})`} the stick has the length {long < 0.001 ? long.toPrecision(3) : dec(long, 4)}. The next cut takes {dec(cut * 100, cut < 0.01 ? 2 : 1)} per cent of it.
        </p>
        <p className="big">{i === 0 ? `${dec(now * 100, now > 0.99 ? 2 : 1)} per cent of this stick are dust.` : "No part of its length is dust."}</p>
        <p>
          {i === 1
            ? "Here every stick looks like the first one. However deep you go, the cuts take a third each time, and in the end they take the whole length. The points that are never cut out have together the length 0."
            : n === 0
              ? "Half of it. Now go in."
              : n < 5
                ? "The gaps become smaller and smaller compared with the stick."
                : "You hardly see a gap any more. But they are there, in this stick and in every smaller one."}
        </p>
      </div>
    </>
  );
}
