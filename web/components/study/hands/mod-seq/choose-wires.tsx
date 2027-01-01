"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import Net from "./net";
import { decide, loops, pieces, WIRES } from "./seq";

const GIVEN = [
  { name: "a comb is left", away: [2, 3, 4, 5] },
  { name: "a snake is left", away: [6, 7, 10, 11] },
  { name: "all at one corner, and two more", away: [0, 3, 5, 6] },
  { name: "only three", away: [0, 3, 5] },
];

/** The reader sets wires aside until a tree is left, and then chooses the currents in them. The tree has no choice. */
export default function ChooseWires() {
  const [{ away, k }, set] = useState({ away: GIVEN[0].away, k: [5, 1, 2, 3] });
  const left = WIRES.filter((_, i) => !away.includes(i));
  const whole = new Set(pieces(left)).size === 1;
  const tree = whole && !loops(left);
  const now = tree ? decide(WIRES.map((_, i) => (away.includes(i) ? k[away.indexOf(i)] : null))) : undefined;
  return (
    <>
      <p>Press wires to set them aside. The others shall be a tree. Then you may choose the currents in the wires set aside.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.away.join() === away.join())} on={(i) => set({ away: GIVEN[i].away, k })} label="Wires to set aside first" />
      <div className="duo">
        <Net is={WIRES.map((_, i) => (away.includes(i) ? "chosen" : undefined))} now={now} press={(i) => set({ away: away.includes(i) ? away.filter((j) => j !== i) : [...away, i].sort((a, b) => a - b), k })} says="Nine junctions and the wires between them" />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{tree ? "The tree has no choice." : whole ? "There is still a loop." : "What is left falls apart."}</p>
          {tree ? (
            <>
              <p>
                My currents, in the coloured wires:{" "}
                {away.map((w, j) => (
                  <span key={w}>
                    {j ? ", " : ""}
                    <Scrub value={k[j]} min={-9} max={9} label={`The current from ${WIRES[w][0] + 1} to ${WIRES[w][1] + 1}`} on={(v) => set({ away, k: k.map((o, l) => (l === j ? v : o)) })} />
                  </span>
                ))}
                .
              </p>
              <p>They are listed as one reads: first the wires that lie, from above, then those that stand. A positive number goes to the right or down. All other currents follow, one after the other, beginning at the ends of the tree.</p>
            </>
          ) : whole ? (
            <p>
              {away.length} {away.length === 1 ? "wire is" : "wires are"} set aside. In the loop that is left one could still send a current round, and the wires set aside would not notice it. Set one of its wires aside too.
            </p>
          ) : (
            <p>Between the pieces there are only wires that are set aside. Their currents must balance, so they cannot all be chosen freely. Put one of them back.</p>
          )}
        </div>
      </div>
    </>
  );
}
