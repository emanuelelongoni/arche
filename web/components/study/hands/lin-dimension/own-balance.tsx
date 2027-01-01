"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { Triple } from "../lin-shared/parts";
import { balance } from "./balance";
import "./dimension.css";

const GIVEN = [
  { name: "one equation", rows: [[1, 2, -1]] },
  { name: "two", rows: [[1, -1, 0], [0, 1, -1]] },
  { name: "two alike", rows: [[1, 1, 1], [2, 2, 2]] },
  { name: "nothing lost", rows: [[1, 1, 0], [0, 1, 1], [1, 0, 1]] },
  { name: "all lost", rows: [[0, 0, 0], [0, 0, 0]] },
];
const zero = (n: number) => Array(n).fill(0);

/** A map of the reader's own from the space of all (x, y, z), and a basis in two parts: what goes to 0, and what arrives. */
export default function OwnBalance() {
  const [rows, set] = useState(GIVEN[1].rows);
  const { lost, kept } = balance(rows);
  const m = rows.length;
  return (
    <>
      <p>
        <i>T</i> sends (<i>x</i>, <i>y</i>, <i>z</i>) to{" "}
        <Scrub value={m} min={1} max={4} px={26} label="How many numbers" on={(n) => set([...rows, [1, 0, 0], [0, 1, 0], [0, 0, 1]].slice(0, n))} /> {m === 1 ? "number" : "numbers"}. Or begin with
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.rows.join(";") === rows.join(";"))} on={(i) => set(GIVEN[i].rows)} label="A map to begin with" />
      <div className="duo duo--even">
        <div className="forms">
          {rows.map((r, i) => (
            <p key={i}>
              {r.map((n, j) => (
                <span key={j}>
                  {j > 0 && " + "}
                  <Scrub value={n} min={-5} max={5} px={18} label={`Row ${i + 1}, the number at ${"xyz"[j]}`} on={(v) => set(rows.map((s, k) => (k === i ? s.map((o, l) => (l === j ? v : o)) : s)))} />
                  &thinsp;<i>{"xyz"[j]}</i>
                </span>
              ))}
            </p>
          ))}
        </div>
        <div className="parted" aria-label="A basis in two parts" role="group">
          {lost.map((v, i) => (
            <p key={`l${i}`} data-lost="">
              <Triple v={v} /> <span>↦</span> <Triple v={zero(m)} />
            </p>
          ))}
          {kept.map(({ v, to }, i) => (
            <p key={`k${i}`}>
              <Triple v={v} /> <span>↦</span> <Triple v={to} />
            </p>
          ))}
        </div>
      </div>
      <div className="duo__say parted__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">
          {lost.length} lost, {kept.length} arrive{kept.length === 1 && "s"}, and {lost.length} + {kept.length} = 3.
        </p>
        <p>
          {lost.length === 0
            ? "Only 0 is sent to 0. The three images are independent."
            : `${lost.length === 3 ? "Every vector is" : lost.length === 2 ? "The two shaded vectors are a basis of what is" : "The shaded vector is a basis of what is"} sent to 0. ${kept.length ? `Complete ${lost.length === 1 ? "it" : "them"} to a basis: the ${kept.length === 1 ? "image of the other vector is" : "images of the other two are"} a basis of all that is reached.` : "Nothing but 0 is reached."}`}{" "}
          {m > 3 ? "Four numbers cannot make more arrive than there was." : kept.length === m ? (m === 3 ? "The map reaches everything, and loses nothing." : "All lists are reached.") : `The lists of ${m} ${m === 1 ? "number" : "numbers"} are not all reached.`}
        </p>
      </div>
    </>
  );
}
