"use client";

import { useState } from "react";
import { FAMILIES, missed, PARTNERS, reached, START } from "./missed";
import "./size.css";

const LETTERS = ["abc", "de", "uvwx"];
const ELEMENT = ["1", "2", "3", "4", "5", "6"];

/** Six elements in three families, each with a triple of letters that the reader may change, and the triple that nobody has. */
export default function Columns() {
  const [F, setF] = useState(START);
  const free = missed(F);
  const turn = (k: number, i: number) => setF(F.map((r, l) => (l === k ? r.map((v, j) => (j === i ? (v + 1) % PARTNERS[i] : v)) : r)));
  return (
    <div className="duo">
      <div className="columns" role="group" aria-label="Six elements in three families. Each has one letter from each column.">
        {F.map((r, k) => (
          <div key={k} className="columns__row" data-first={(k > 0 && FAMILIES[k] !== FAMILIES[k - 1]) || undefined}>
            <span>{ELEMENT[k]}</span>
            {r.map((v, i) => (
              <button key={i} type="button" data-own={FAMILIES[k] === i || undefined} aria-label={`Element ${ELEMENT[k]}, column ${i + 1}: ${LETTERS[i][v]}. Change it.`} onClick={() => turn(k, i)}>
                {LETTERS[i][v]}
              </button>
            ))}
          </div>
        ))}
        <div className="columns__row columns__free">
          <span />
          {free.map((v, i) => (
            <b key={i}>{LETTERS[i][v]}</b>
          ))}
        </div>
      </div>
      <div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            Nobody has <i>{free.map((v, i) => LETTERS[i][v]).join(" ")}</i>.
          </p>
          {PARTNERS.map((n, i) => {
            const own = FAMILIES.map((f, k) => (f === i ? ELEMENT[k] : "")).filter(Boolean);
            const has = [...reached(F, i)].sort().map((v) => LETTERS[i][v]);
            return (
              <p key={i} className="columns__why">
                {own.length > 1 ? `${own.slice(0, -1).join(", ")} and ${own[own.length - 1]} have` : `${own[0]} has`} only <i>{has.join(", ")}</i> of <i>{[...LETTERS[i]].join(", ")}</i>.
              </p>
            );
          })}
        </div>
      </div>
    </div>
  );
}
