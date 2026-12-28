"use client";

import { useState } from "react";
import { Rings, count } from "../grp-permutations/draw";
import { after, order, upTo, type Perm } from "../grp-permutations/perm";
import { EIGHT, SEVEN } from "./few";

const SAYS: Record<string, string> = { t: "add 1", m: "double", w: "−1/z, and W" };
/** The most recent letters of a long word. */
const shown = (w: string) => (w.length > 14 ? `${[...w.slice(0, 14)].join(" ")} …` : [...w].join(" "));
const fixed = (p: Perm) => p.filter((y, x) => y === x).length;

/** One word in t, m, w, read in both groups at once: on the eight points of the line, and on the seven points of the plane. */
export default function TwoModels() {
  const [{ word, p, q, seen }, set] = useState({ word: "w", p: EIGHT.w, q: SEVEN.w, seen: [upTo(8).join(), EIGHT.w.join()] });
  const press = (l: string) => {
    const [a, b] = [after(EIGHT[l], p), after(SEVEN[l], q)];
    set({ word: l + word, p: a, q: b, seen: seen.includes(a.join()) ? seen : [...seen, a.join()] });
  };
  const o = order(p);
  return (
    <>
      <p>Each letter is put in front of the word, so it acts last. The same word is carried out in both groups.</p>
      <p className="hands__acts">
        {Object.keys(SAYS).map((l) => (
          <button key={l} type="button" className="btn btn--primary" aria-label={`${l}: ${SAYS[l]}`} onClick={() => press(l)}>
            <i>{l}</i>
          </button>
        ))}
        <button type="button" className="btn" onClick={() => set({ word: "", p: upTo(8), q: upTo(7), seen })}>
          Empty the word
        </button>
      </p>
      <div className="duo duo--even">
        <div>
          <p className="lab">2 × 2 matrices modulo 7: eight points</p>
          <Rings p={p} H={250} names={(x) => (x === 7 ? "∞" : x)} label="What the word does with the eight points" />
        </div>
        <div>
          <p className="lab">3 × 3 matrices modulo 2: seven points</p>
          <Rings p={q} H={250} label="What the word does with the seven points" />
        </div>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">{o === 1 ? (word ? `${shown(word)} is the identity, in both groups.` : "The empty word is the identity.") : `${shown(word)} has order ${o}, in both groups.`}</p>
        <p>
          {o === 1 ? "Nothing moves, neither here nor there." : `It leaves ${fixed(p) || "none"} of the eight points in ${fixed(p) === 1 ? "its" : "their"} place, and ${fixed(q) || "none"} of the seven.`} You have met {count(seen.length, "element")} of 168.
        </p>
      </div>
    </>
  );
}
