"use client";

import { useState, type CSSProperties } from "react";
import { Scrub } from "../kit";
import { upTo } from "./groups";
import { power, shuffled } from "./whole";
import { often, sup } from "./said";
import "./shuffle.css";
import { Raised } from "./raised";

/** A pack of cards that the reader cuts in the middle and lets fall into each other, as often as they like. */
export default function Shuffle() {
  const [size, setSize] = useState(8);
  const [times, setTimes] = useState(0);
  const [pack, setPack] = useState(upTo(8));
  const back = pack.every((c, i) => c === i);
  const m = size - 1;
  const again = (k: number, from = pack, done = times) => {
    let p = from;
    for (let i = 0; i < k; i++) p = shuffled(p);
    setPack(p);
    setTimes(done + k);
  };
  const place = power(2, times, m);
  return (
    <Raised>
      <p>
        A pack of{" "}
        <Scrub
          value={size}
          min={4}
          max={60}
          step={2}
          px={12}
          label="Number of cards"
          on={(n) => {
            setSize(n);
            setPack(upTo(n));
            setTimes(0);
          }}
        />{" "}
        cards. The number on a card is the place that it had at the beginning.
      </p>
      <div className="pack" role="img" aria-label={`The pack from the top: ${pack.join(", ")}`}>
        {pack.map((c, i) => (
          <span key={i} data-one={c === 1 || undefined} style={{ "--shade": `${Math.round((100 * c) / m)}%` } as CSSProperties}>
            {c}
          </span>
        ))}
      </div>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" onClick={() => again(1)}>
          Shuffle once
        </button>
        <button type="button" className="btn" disabled={!times} onClick={() => again(0, upTo(size), 0)}>
          Begin again
        </button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as CSSProperties}>
        <p className="big">{!times ? "Not shuffled yet." : back ? `After ${times} shuffles every card is back.` : `Shuffled ${often(times)}.`}</p>
        <p>
          {times
            ? `Card 1 is at the place ${pack.indexOf(1)}, and 2${sup(times)} leaves the remainder ${place} modulo ${m}.${back ? (times < m - 1 ? "" : ` No pack of ${size} cards ever needs more, as we shall see.`) : ""}`
            : `Follow card 1, which is outlined. After each shuffle its place is a power of 2, modulo ${m}.`}
        </p>
      </div>
    </Raised>
  );
}
