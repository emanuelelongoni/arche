"use client";

import { Fragment } from "react";
import { Scrub, kept, signed } from "../kit";
import { CARDS, sums } from "./decks";
import "./projective.css";

const own = kept({ x: [2, 1, 0, 1, 3, 0, -1] });
const NAMES = "ABCDEFG";

/** Seven numbers for the seven pictures of the small deck: the sums of the cards, and the equation between the squares. */
export default function AddSquares() {
  const { x } = own.use();
  const s = sums(x);
  return (
    <>
      <p>
        Try it with the deck of seven cards. Give a number to each picture:{" "}
        {x.map((v, i) => (
          <Fragment key={i}>
          <span style={{ whiteSpace: "nowrap" }}>
            {NAMES[i]} = <Scrub value={v} min={-5} max={5} px={20} label={`The number of the picture ${NAMES[i]}`} on={(v) => own.set({ x: x.map((o, j) => (j === i ? v : o)) })} />
            {i < 6 ? "," : "."}
          </span>{" "}
          </Fragment>
        ))}
      </p>
      <div className="duo">
        <div className="geo-cards">
          {CARDS.map((c, i) => (
            <div key={i}>
              {c.map((j) => NAMES[j]).join(" ")}
              <b>{signed(s.cards[i])}</b>
            </div>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">Both sides are {s.left}.</p>
          <p>The squares of the seven sums add up to {s.left}.</p>
          <p>
            The squares of the seven numbers add up to {s.squares}, and the numbers to <i>w</i> = {signed(s.w)}. Here each picture is on 3 cards, so the factor is 2: we get 2 · {s.squares} + {s.w * s.w} = {s.right}.
          </p>
        </div>
      </div>
    </>
  );
}
