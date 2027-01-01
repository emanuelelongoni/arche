"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { upTo } from "../ring-quotient/integers";
import Net from "./net";
import { loops, pieces, WIRES } from "./seq";

const GIVEN = [
  { name: "the window", on: upTo(12) },
  { name: "a comb", on: [0, 1, 6, 7, 8, 9, 10, 11] },
  { name: "the border", on: [0, 1, 4, 5, 6, 8, 9, 11] },
  { name: "three rows", on: [0, 1, 2, 3, 4, 5] },
];

/** The window with wires taken out or put in by the reader: pieces, wires, and the number of free currents. */
export default function Network() {
  const [on, set] = useState(GIVEN[2].on);
  const wires = on.map((i) => WIRES[i]);
  const c = new Set(pieces(wires)).size;
  const h = loops(wires);
  return (
    <>
      <p>Press a wire to cut it, or to join it again. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.on.join() === on.join())} on={(i) => set(GIVEN[i].on)} label="A network to begin with" />
      <div className="duo">
        <Net is={WIRES.map((_, i) => (on.includes(i) ? undefined : "away"))} press={(i) => set((o) => (o.includes(i) ? o.filter((j) => j !== i) : [...o, i].sort((a, b) => a - b)))} says="Nine junctions and the wires between them" />
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p>
            {on.length} {on.length === 1 ? "wire" : "wires"}, 9 junctions, {c} {c === 1 ? "piece" : "pieces"}.
          </p>
          <p className="big">
            {on.length} − 9 + {c} = {h}
          </p>
          <p>
            {h === 0
              ? "There is no loop. The only current that piles up nowhere is 0."
              : h === 1
                ? "There is one loop. A current can go round it, as strong as one likes, and there is no other."
                : `One can choose ${h} currents freely, and then all the others are decided.`}
          </p>
          {c > 1 && <p>A junction without any wire is a piece of its own.</p>}
        </div>
      </div>
    </>
  );
}
