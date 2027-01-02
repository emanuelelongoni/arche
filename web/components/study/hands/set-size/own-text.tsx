"use client";

import { useState } from "react";
import { number, SIGNS, spell } from "./fractions";
import "./size.css";

const LONG = 36;

/** A text of the reader's own, spelled in zeros and ones, and its place in the list of all words. */
export default function OwnText() {
  const [text, set] = useState("yes");
  const place = number(text);
  const digits = place.toString().length;
  return (
    <>
      <label className="owntext">
        <span>Your text, in small letters:</span>
        <input type="text" value={text} maxLength={LONG} spellCheck={false} autoComplete="off" onChange={(e) => set([...e.target.value.toLowerCase()].filter((c) => SIGNS.includes(c)).join(""))} />
      </label>
      <p className="digits digits--blocks" aria-label="Spelled with zeros and ones, a one in front">
        <b>1</b>
        {spell(text).map((w, i) => (
          <span key={i}>{w}</span>
        ))}
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.2em" } as React.CSSProperties}>
        <p className="big digits--place">Place {place.toLocaleString("en")}</p>
        <p>{text === "" ? "The empty word is a word too, and it is the first of all." : `This number has ${digits} digit${digits === 1 ? "" : "s"}. Whoever gets it can read your text again: write it in base two, leave out the first 1, and cut the rest into blocks of five.`}</p>
      </div>
    </>
  );
}
