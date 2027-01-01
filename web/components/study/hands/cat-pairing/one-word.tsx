"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { LETTERS, find, hide, numbers, spelled } from "./code";
import "./one-word.css";

const WORDS = ["rain", "a   ", "    ", "love"];
const long = (n: bigint) => n.toString().replace(/\B(?=(\d{3})+$)/g, " ");

/** Four letters in one number, and four numbers in every number. */
export default function OneWord() {
  const [code, set] = useState(() => hide(numbers("rain")));
  const four = find(code, 4);
  const word = spelled(four);
  const [abc] = find(code, 2);
  const [ab] = find(code, 3);
  const letters = four.every((n) => n < 27n);
  const put = (i: number, v: number) => set(hide(four.map((n, j) => (j === i ? BigInt(v) : n))));
  return (
    <>
      <p>Four letters, the empty place is 0, a is 1, b is 2, and so on. Hide the first two in one number, hide this and the third, and hide this and the fourth.</p>
      <Choose names={["rain", "a", "nothing", "love"]} at={WORDS.findIndex((w) => w === word)} on={(i) => set(hide(numbers(WORDS[i])))} label="A word" />
      <p className="letters">
        {four.map((n, i) => (
          <span key={i}>{n < 27n ? <Scrub value={Number(n)} min={0} max={26} label={`Letter ${i + 1}`} show={(v) => (v ? LETTERS[v] : "␣")} on={(v) => put(i, v)} /> : <b>{long(n)}</b>}</span>
        ))}
      </p>
      <p className="hands__acts neighbours">
        <button type="button" className="btn" disabled={code === 0n} onClick={() => set(code - 1n)}>
          One less
        </button>
        <span className="big code">{long(code)}</span>
        <button type="button" className="btn" onClick={() => set(code + 1n)}>
          One more
        </button>
      </p>
      <div className="duo__say" style={{ "--say": "9em" } as React.CSSProperties} aria-live="polite">
        <p>
          {code === 0n ? "The number 0 is a word too: four empty places." : `Read it back: ${long(code)} is the code of ${long(abc)} and ${long(four[3])}. ${long(abc)} is the code of ${long(ab)} and ${long(four[2])}. And ${long(ab)} is the code of ${long(four[0])} and ${long(four[1])}.`}
        </p>
        <p>{letters ? "Go to a neighbour of your number. It hides four numbers as well." : "One of the four numbers is too large for a letter. But four numbers they are, and no others have this code."}</p>
      </div>
    </>
  );
}
