"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import Net from "./net";
import { whirls } from "./seq";

const GIVEN = [
  { name: "all four alike", k: [1, 1, 1, 1] },
  { name: "only one", k: [3, 0, 0, 0] },
  { name: "like a chessboard", k: [2, -2, -2, 2] },
  { name: "four of my own", k: [3, 1, -2, 4] },
];
const PANE = ["above on the left", "above on the right", "below on the left", "below on the right"];

/** Four whirls with strengths of the reader's own, and the current that they make together. */
export default function Whirls() {
  const [k, set] = useState(GIVEN[3].k);
  const now = whirls(k);
  const same = k.every((s) => s === k[0]);
  const inside = now[0] - now[1];
  return (
    <>
      <p>
        Give each pane a whirl, clockwise if the number is positive:{" "}
        {k.map((s, i) => (
          <span key={i}>
            {i ? ", " : ""}
            {PANE[i]} <Scrub value={s} min={-9} max={9} label={`The whirl ${PANE[i]}`} on={(v) => set(k.map((o, j) => (j === i ? v : o)))} />
          </span>
        ))}
        .
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.k.join() === k.join())} on={(i) => set(GIVEN[i].k)} label="Whirls to begin with" />
      <div className="duo">
        <Net now={now} says={`The currents of the whirls ${k.map(signed).join(", ")}`} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p>In a wire at the border flows one whirl. In a wire inside flows the difference of two.{now.some((x) => x < 0) ? " A minus sign means: the other way." : ""}</p>
          <p className="big">{k.every((s) => !s) ? "Nothing flows." : same ? "Inside, everything cancels." : "Nothing piles up anywhere."}</p>
          <p>
            {k.every((s) => !s)
              ? "Only if all four numbers are 0 is there no current at all."
              : same
                ? `What is left is one walk round the whole window, with the current ${Math.abs(k[0])}.`
                : `Look at the junction in the middle of the upper border. ${signed(now[0])} comes from the left and ${signed(now[1])} goes on to the right. The rest, ${signed(inside)}, goes down.`}
          </p>
        </div>
      </div>
    </>
  );
}
