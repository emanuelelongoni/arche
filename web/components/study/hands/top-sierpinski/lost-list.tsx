"use client";

import { Choose, kept } from "../kit";
import { ALL, isTopology, points } from "../top-nearness/family";
import "../top-nearness/spaces.css";
import "./rows.css";

/** Rows are subsets of {a, b, c}: the places where the ones stand, as in top-nearness/family. */
const own = kept({ rows: [0, 2, 3, 6, 7] });
const GIVEN = [
  { name: "the list that was found", rows: [0, 2, 3, 6, 7] },
  { name: "a row lost", rows: [0, 3, 6, 7] },
  { name: "all of them", rows: [0, 1, 2, 3, 4, 5, 6, 7] },
];
const ROWS = [0, 1, 2, 4, 3, 5, 6, 7];
const digits = (s: number) => [0, 1, 2].map((x) => (s & (1 << x) ? "1" : "0")).join("");
const braces = (s: number) => (s === 0 ? "∅" : s === ALL ? "X" : `{${points(s).map((x) => "abc"[x]).join(", ")}}`);
const small = (f: number[]) => [...f].sort((a, b) => points(a).length - points(b).length || a - b);

/** What is missing, so that the rows were the list of a space. */
function fault(rows: number[]) {
  if (!rows.includes(0)) return "The row 000 is missing. Every space has it.";
  if (!rows.includes(ALL)) return "The row 111 is missing. Every space has it.";
  for (const a of rows)
    for (const b of rows) {
      if (!rows.includes(a | b)) return `With ${digits(a)} and ${digits(b)} the list must have their larger values, ${digits(a | b)}.`;
      if (!rows.includes(a & b)) return `With ${digits(a)} and ${digits(b)} the list must have their smaller values, ${digits(a & b)}.`;
    }
  return null;
}

/** The reader's own list of maps to two points: is it the list of a space (`list`), and what do the two keys make of it (`key`)? */
export default function LostList({ show = "list" }: { show?: "list" | "key" }) {
  const { rows } = own.use();
  const good = isTopology(rows);
  const [ones, zeros] = [small(rows), small(rows.map((s) => ALL - s))];
  const same = ones.join() === zeros.join();
  return (
    <>
      <p>{show === "list" ? "Eight rows are possible, with the values at a, b, c. Press a row to take it into your list or to leave it out." : "Your list again. Now nobody tells you the key."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => small(g.rows).join() === ones.join())} on={(i) => own.set({ rows: GIVEN[i].rows })} label="A list to begin with" />
      <div className="bits" role="group" aria-label="Your list">
        {ROWS.map((s) => (
          <button key={s} type="button" aria-pressed={rows.includes(s)} aria-label={digits(s)} onClick={() => own.set({ rows: rows.includes(s) ? rows.filter((t) => t !== s) : [...rows, s] })}>
            {[0, 1, 2].map((x) => (
              <i key={x} data-one={s & (1 << x) ? "" : undefined}>
                {s & (1 << x) ? 1 : 0}
              </i>
            ))}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": show === "list" ? "6em" : "10em" } as React.CSSProperties}>
        {!good ? (
          <>
            <p className="big">No space has this list.</p>
            <p>{fault(rows)}</p>
          </>
        ) : show === "list" ? (
          <>
            <p className="big">This is the list of a space.</p>
            <p>Its open sets are {ones.map(braces).join(", ")}.</p>
          </>
        ) : (
          <>
            <p className="big">{same ? "Both keys give the same open sets." : "Each key gives a space, but not the same one."}</p>
            <p>If the ones mark the open sets, these are {ones.map(braces).join(", ")}.</p>
            <p>If the zeros mark them, they are {zeros.map(braces).join(", ")}.</p>
            <p>{same ? "Here every open set is closed as well." : "The list alone does not say which key is right. With a wrong key you take the closed sets for the open ones."}</p>
          </>
        )}
      </div>
    </>
  );
}
