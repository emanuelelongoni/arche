"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { list } from "../grp-permutations/draw";
import { upTo } from "../grp-permutations/perm";
import { rows } from "./series";
import { Poly } from "./poly";
import "./series.css";

/** The kinds of coins are the reader's, and with them the denominator and the rule. */
export default function Coins() {
  const [c, set] = useState([1, 3]);
  const [n, look] = useState(7);
  const a = rows(c, 11);
  const from = c.filter((x) => x <= n);
  const under = [1, ...upTo(6).map((i) => (c.includes(i + 1) ? -1 : 0))];
  while (!under.at(-1)) under.pop();
  return (
    <>
      <p>Which coins are there? Press them.</p>
      <div className="coins" role="group" aria-label="The kinds of coins">
        {upTo(6).map((i) => (
          <button key={i} type="button" aria-pressed={c.includes(i + 1)} aria-label={`Coins of ${i + 1}`} onClick={() => set(c.includes(i + 1) ? c.filter((x) => x !== i + 1) : [...c, i + 1].sort())}>
            {i + 1}
          </button>
        ))}
      </div>
      <div className="terms" role="img" aria-label={`The numbers of rows worth 0 to 11: ${a.join(", ")}`}>
        {a.map((x, i) => (
          <span key={i} className={i === n ? "terms__now" : from.includes(n - i) ? "terms__from" : ""}>
            {x}
            <small>{i}</small>
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">{under.length > 1 ? <>1 / (<Poly p={under} />)</> : "1"}</p>
        <p>
          Rows worth <Scrub value={n} min={0} max={11} px={20} label="How much the row is worth" on={look} />:{" "}
          {n === 0
            ? "one, the empty row."
            : from.length
              ? `${from.length > 1 ? `${from.map((x) => a[n - x]).join(" + ")} = ` : ""}${a[n]}. If the last coin is taken away, ${list(from.map((x) => n - x))} ${from.length > 1 ? "are the values that can be left" : "is left"}.`
              : "none, for no coin is small enough to be the last one."}
        </p>
        <p>{c.length ? "The denominator says it: a coin moves the numbers on by its worth, and each term below the line is one kind of coin." : "Without coins there is only the empty row, and the series is 1."}</p>
      </div>
    </>
  );
}
