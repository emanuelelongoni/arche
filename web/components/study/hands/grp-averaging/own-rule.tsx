"use client";

import { useState, type CSSProperties } from "react";
import { Dial } from "../geo-conics/parts";
import { Choose } from "../kit";
import { free, pair, RENAMINGS } from "./sums";
import "./averaging.css";

const LETTERS = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789+*";

/** The table of a rule for n towns. Entries that a renaming carries to each other are equal. */
export default function OwnRule() {
  const [n, size] = useState(3);
  const [k, choose] = useState(0);
  const [at, press] = useState<number | null>(null);
  const kind = RENAMINGS[k];
  const many = free(kind, n);
  const cells = Array.from({ length: n * n }, (_, i) => pair(kind, n, Math.floor(i / n), i % n));
  return (
    <>
      <Dial id="towns" label={`${n} towns`} value={n} min={3} max={8} on={(x) => (size(x), press(null))} />
      <p>Which renamings leave the rule as it is? For turns and flips think of the towns as the corners of a regular polygon.</p>
      <Choose names={[...RENAMINGS]} at={k} on={(i) => (choose(i), press(null))} label="Renamings that leave the rule as it is" />
      <div className="duo duo--even" style={{ marginTop: 20 }}>
        <div className="table" role="group" aria-label="The table of the rule" style={{ "--n": n } as CSSProperties}>
          {cells.map((c, i) => {
            const deep = many === 1 ? 0 : Math.round((82 * (many - 1 - c)) / (many - 1));
            return (
              <button key={i} type="button" aria-label={`Row ${Math.floor(i / n) + 1}, column ${(i % n) + 1}: ${LETTERS[c]}`} aria-pressed={at === c} data-dark={deep > 45 ? "yes" : "no"} style={{ "--deep": deep } as CSSProperties} onClick={() => press(at === c ? null : c)}>
                {LETTERS[c]}
              </button>
            );
          })}
        </div>
        <div className="duo__say" aria-live="polite">
          <p className="big">
            {many} free {many === 1 ? "number" : "numbers"}.
          </p>
          <p>The table has {n * n} entries. Equal letters are equal numbers.</p>
          <p>{at === null ? "Press an entry to see where the renamings carry it." : `This number stands in ${cells.filter((c) => c === at).length} places.`}</p>
        </div>
      </div>
    </>
  );
}
