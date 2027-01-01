"use client";

import { useState } from "react";
import { climb, first, inWords, SUBSETS } from "./climbing";
import "./choice.css";

const START = [2, 1, 3, 2, 3, 1, 1, 3];

/** The reader writes a number beside each subset of {1, 2, 3}. The page looks at four of them at most and shows two sets with the same number. */
export default function EightNames() {
  const [name, setName] = useState(START);
  const [seen, setSeen] = useState(0);
  const way = climb(name);
  const over = seen === way.length;
  const last = way[way.length - 1];
  const small = first(name, way);
  const at = way[seen - 1];
  const write = (s: number) => {
    setName(name.map((v, i) => (i === s ? (v % 3) + 1 : v)));
    setSeen(0);
  };
  const look = ["", "one number", "two numbers", "three numbers", "four numbers"][seen];
  return (
    <div className="duo">
      <div className="names">
        {SUBSETS.map((s) => (
          <div key={s} data-seen={way.slice(0, seen).includes(s) || undefined} data-found={(over && (s === small || s === last)) || undefined}>
            <span>{inWords(s)}</span>
            <button type="button" onClick={() => write(s)} aria-label={`Beside ${inWords(s)} stands ${name[s]}. Change it`}>
              {name[s]}
            </button>
          </div>
        ))}
      </div>
      <div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
          <p className="big">{seen === 0 ? "I have seen nothing yet." : over ? `${inWords(small)} and ${inWords(last)}` : `I look at ${inWords(at)}.`}</p>
          <p>
            {seen === 0
              ? "Press the numbers to change them. Then let me look at one after the other."
              : over
                ? `Beside both stands ${name[last]}, and it lies only in the larger set. I have looked at ${look}.`
                : `Beside it stands ${name[at]}. So I want to see ${inWords(way[seen])} next.`}
          </p>
        </div>
        <div className="hands__acts">
          <button type="button" className="drill__link" onClick={() => setSeen(over ? 0 : seen + 1)}>
            {over ? "Once more" : "Look at one"}
          </button>
        </div>
      </div>
    </div>
  );
}
