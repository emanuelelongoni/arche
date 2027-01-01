"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { factorial, upTo } from "../grp-permutations/perm";
import { binom, words } from "./count";
import "./tally.css";

const NAMES = "APYT";
const START = [0, 1, 0, 2, 0, 1];

/** A word of the reader's own, and the numbers that belong to its letters. */
export default function Letters() {
  const [w, set] = useState(START);
  const k = upTo(4).map((i) => w.filter((x) => x === i).length);
  const used = upTo(4).filter((i) => k[i]);
  const n = w.length;
  const fibre = used.reduce((p, i) => p * factorial(k[i]), 1);
  let free = n;
  const places = used.slice(0, -1).map((i) => {
    const b = binom(free, k[i]);
    free -= k[i];
    return b;
  });
  return (
    <>
      <p>
        <Scrub value={n} min={1} max={9} px={26} label="How many letters" on={(v) => set(upTo(v).map((i) => w[i] ?? 0))} /> {n === 1 ? "letter" : "letters"}. Press a letter to change it.
      </p>
      <div className="tiles">
        {w.map((x, i) => (
          <button key={i} type="button" data-k={x} aria-label={`Place ${i + 1}: ${NAMES[x]}`} onClick={() => set(w.map((y, j) => (j === i ? (y + 1) % 4 : y)))}>
            {NAMES[x]}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
        <p className="big">
          {factorial(n)} / {fibre} = {words(k)} {words(k) === 1 ? "word" : "words"}
        </p>
        <p>
          {fibre === 1
            ? `All letters are different, and each of the ${factorial(n)} arrangements is a word of its own.`
            : `Give names to equal letters. In your word the names can be put back in ${used.filter((i) => k[i] > 1).map((i) => `${k[i]}!`).join(" · ")} = ${fibre} ways, and in every other word with the same letters as well.`}
        </p>
        <p>
          {used.length === 1
            ? "There is only one kind of letter, and nothing to choose."
            : `Or choose places: ${used.slice(0, -1).map((i, j) => `${places[j]} ways for ${NAMES[i]}`).join(", then ")}. ${places.length > 1 ? `${places.join(" · ")} = ${words(k)}.` : ""}`}
        </p>
      </div>
    </>
  );
}
