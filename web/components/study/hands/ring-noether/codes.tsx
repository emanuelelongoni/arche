"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { encode, matrix } from "./ideals";
import "./noether.css";

const WORDS = ["ab", "aabb", "aaabbb", "ba", "aab", "abb", "abab"];
const START: Record<string, string[]> = { "the first pair": ["0", "10", "01", "0"], "another pair": ["010", "0", "01", "00"] };

/** Two codes of the reader's own. On which words do they agree? */
export default function Codes() {
  const [c, set] = useState(START["the first pair"]);
  const [w, pick] = useState("aabb");
  const names = Object.keys(START);
  const both = (word: string) => [encode(word, c[0], c[1]), encode(word, c[2], c[3])];
  const agree = (word: string) => both(word)[0] === both(word)[1];
  const [p, q] = both(w);
  let k = 0;
  while (k < p.length && p[k] === q[k]) k++;
  const m = [p, q].map((v) => matrix(v));
  return (
    <>
      <Choose names={names} at={names.findIndex((n) => START[n].join() === c.join())} on={(i) => set(START[names[i]])} label="Examples" />
      <div className="rn-codes">
        {[0, 2].map((j) => (
          <p key={j}>
            {[0, 1].map((i) => (
              <label key={i}>
                <i>{"ab"[i]}</i> becomes
                <input value={c[i + j]} maxLength={6} inputMode="numeric" autoComplete="off" aria-label={`${j ? "Second" : "First"} code, the word for ${"ab"[i]}, in the signs 0 and 1`} onChange={(e) => set(c.map((v, l) => (l === i + j ? e.target.value.replace(/[^01]/g, "") : v)))} />
              </label>
            ))}
          </p>
        ))}
      </div>
      <div className="rn-list" role="group" aria-label="Words to test">
        {WORDS.map((v) => (
          <button key={v} type="button" aria-pressed={v === w} onClick={() => pick(v)}>
            <i>{v}</i> {agree(v) ? "=" : "≠"}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as CSSProperties}>
        {[p, q].map((v, i) => (
          <p key={i} className="rn-word">
            {i ? "Second" : "First"} code of <i>{w}</i>: {v.slice(0, k)}
            {v.length > k ? <b>{v.slice(k)}</b> : v ? null : "the empty word"}
          </p>
        ))}
        <p className="big">
          {p === q
            ? "They agree on this word."
            : c[0].length * [...w].filter((l) => l === "a").length + c[1].length * [...w].filter((l) => l === "b").length === q.length
              ? "They are equally long, and they do not agree."
              : "They do not even have the same length."}
          {agree("ab") && agree("aabb") ? " As they agree on ab and on aabb, they agree on all words with first n times a and then n times b." : ""}
        </p>
        <p>
          As matrices, with <i>A</i> for 0 and <i>B</i> for 1 as below, row by row: ({m[0][0]}, {m[0][1]}), ({m[0][2]}, {m[0][3]}) and ({m[1][0]}, {m[1][1]}), ({m[1][2]}, {m[1][3]}).
        </p>
      </div>
    </>
  );
}
