"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { upTo } from "../ring-quotient/integers";
import { room, shorter, survivor } from "./free";
import "../ring-quotient/cells.css";

const GIVEN = ["sp", "pt", "tsq", "pps"];
const L = ["s", "t", "p", "q"];

/** A word in the moves of the hotel, made by the reader: where it sends the guests of the first rooms, and what is left of it. */
export default function Hotel() {
  const [w, set] = useState("sp");
  const left = shorter(w);
  const first = left && /[pq]/.test(left) ? survivor(left) : null;
  const rest = first === null ? "" : ` The first guest who gets a room is the one in room ${first}. This guest goes to room ${room(w, first)}.`;
  return (
    <>
      <p>Put moves together. Each new one is done after the others, so it stands on the left. Below is where the guests of the rooms 0 to 7 go. The word “zero” means the zero vector, and 0 is a room.</p>
      <Choose names={GIVEN} at={GIVEN.indexOf(w)} on={(i) => set(GIVEN[i])} label="A product to begin with" />
      <div className="hands__acts">
        {L.map((l) => (
          <button key={l} type="button" className="drill__link" aria-label={`Then ${l}`} disabled={w.length > 7} onClick={() => set(l + w)}>
            then <i>{l}</i>
          </button>
        ))}
        <button type="button" className="drill__link" onClick={() => set("")}>
          Begin again
        </button>
      </div>
      <div className="places" style={{ "--n": 8, "--few": 4 } as React.CSSProperties}>
        {upTo(8).map((i) => {
          const r = room(w, i);
          return (
            <span key={i} data-on={r === null ? "none" : "part"}>
              <span>
                <small>room {i}</small>
                {r ?? "zero"}
              </span>
            </span>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
        <p className="big">
          {!w ? "No move yet: everybody stays. This is 1." : left === null ? `${w} = 0` : left === w ? w : `${w} = ${left || 1}`}
        </p>
        <p>
          {!w
            ? "Each guest is in the old room."
            : left === null
              ? "Somewhere pt or qs occurs in it, perhaps after shortening. All guests are sent to the zero vector."
              : left === w
                ? /[pq]/.test(w)
                  ? "Nothing can be shortened. Some guests are sent to the zero vector, and the others get rooms of their own." + rest
                  : "Nothing can be shortened. Every guest has a room of their own, but some rooms stay empty."
                : "Wherever ps or qt occurs, it can be left out, for ps = qt = 1: one moves by s and goes back by p, or moves by t and goes back by q. The other order, sp or tq, is not 1." + rest}
        </p>
      </div>
    </>
  );
}
