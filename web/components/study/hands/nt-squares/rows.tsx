"use client";

import { Fragment, useMemo, useState } from "react";
import { Choose } from "../kit";
import { meets } from "./squares";
import { own } from "./own";
import "./squares.css";

const GIVEN = [207, 21, 231, 4389];
const LARGEST = 302841;
const CHANCES = Array.from({ length: 16 }, (_, i) => 4 * i + 3);

/** One diameter and its odd multiples. What comes from its factors happens in each row. */
export default function Rows() {
  const mine = own.use().m;
  const [m, setM] = useState(GIVEN[0]);
  const [shown, setShown] = useState(false);
  // A chosen diameter stays in the list while the reader plays on with another one.
  const all = [...new Set([...GIVEN, m, ...(mine && mine <= LARGEST ? [mine] : [])])];
  const [n, setN] = useState(12);
  const rows = useMemo(() => Array.from({ length: n }, (_, i) => CHANCES.map((t) => !!meets(m * (2 * i + 1), t))), [m, n]);
  const clear = CHANCES.filter((_, j) => rows.every((r) => !r[j]));
  return (
    <>
      <p>Each row is a diameter, and each column a chance of the paper. A dot says that the circle meets a crossing there.</p>
      <Choose names={all.map((v) => (v === mine && !GIVEN.includes(v) ? `${v}, yours` : v))} at={all.indexOf(m)} on={(i) => (setM(all[i]), setShown(false))} label="Diameter in the first row" />
      <div className="sq__table" data-long={n > 12 || undefined} role="img" aria-label={`The diameter ${m} times 1, 3, 5 and so on up to ${2 * n - 1}, and where each circle meets a crossing`}>
        <b />
        {CHANCES.map((t) => (
          <span key={t}>{t}</span>
        ))}
        {rows.map((r, i) => (
          <Fragment key={i}>
            <b>{i ? `· ${2 * i + 1}` : m}</b>
            {r.map((hit, j) => (
              <i key={j} data-hit={hit || undefined} />
            ))}
          </Fragment>
        ))}
      </div>
      <p aria-live="polite">
        {shown ? (
          <>
            In all {n} rows these chances pass: <b>{clear.join(", ") || "none"}</b>.
          </>
        ) : (
          "Which chances pass in every row?"
        )}
      </p>
      <p className="sq__one">
        <button type="button" onClick={() => setN(n > 12 ? 12 : 36)}>
          {n > 12 ? "only 12 rows" : "24 more rows"}
        </button>{" "}
        {!shown && (
          <button type="button" onClick={() => setShown(true)}>
            compare
          </button>
        )}
      </p>
      {mine && mine > LARGEST && <p className="sq__note">Your diameter {mine} is too large for this table. It takes diameters up to {LARGEST}.</p>}
    </>
  );
}
