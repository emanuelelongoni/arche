"use client";

import { useState } from "react";
import { count } from "../grp-permutations/draw";
import { type Graph, joined, line } from "./graph";
import { Net } from "./net";

const AT = [[90, 270], [290, 270], [290, 120], [90, 120], [190, 34]];
const NAMES = ["lower left", "lower right", "upper right", "upper left", "the tip"];
const G: Graph = { n: 5, l: [[0, 1], [1, 2], [2, 3], [0, 3], [0, 2], [1, 3], [2, 4], [3, 4]] };
const START = [0, 1, 2, 0];

/** The house, drawn with one stroke, or not. */
export default function House() {
  const [way, go] = useState(START);
  const [no, say] = useState("");
  const [done, finish] = useState<string[]>([]);
  const used = way.slice(1).map((y, i) => line(way[i], y).join());
  const here = way.at(-1);
  const open = G.l.filter((e) => here !== undefined && e.includes(here) && !used.includes(e.join())).map((e) => e.find((y) => y !== here)!);
  const left = 8 - used.length;
  const press = (x: number) => {
    if (here === undefined) return go([x]);
    if (open.includes(x)) {
      say("");
      go([...way, x]);
      if (left === 1) finish([...new Set([...done, `${NAMES[way[0]]} to ${NAMES[x]}`])]);
    } else if (x !== here) say(joined(G, here, x) ? "This line is drawn already." : "No line leads there from here.");
  };
  const stuck = here !== undefined && !open.length && left > 0;
  return (
    <div className="duo">
      <Net
        g={G}
        at={AT}
        W={380}
        H={300}
        r={13}
        press={press}
        names={() => ""}
        look={(x) => (x === here ? "spot--on" : here === undefined || open.includes(x) ? "" : "spot--stays")}
        line={(i) => (used.includes(G.l[i].join()) ? "" : "pway--pale")}
        label="The house. Press the corner to which the pencil goes next."
      />
      <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
        <p className="big">{here === undefined ? "Where do you begin?" : !left ? "All eight lines." : stuck ? "Stuck." : `${count(used.length, "line")} drawn.`}</p>
        <p>
          {here === undefined
            ? "Press a corner."
            : !left
              ? "And you never lifted the pencil."
              : stuck
                ? `Every line at this corner is drawn, and ${count(left, "line")} ${left === 1 ? "is" : "are"} still missing.`
                : no || "Press the corner to which the pencil goes next."}
        </p>
        {done.length > 0 && <p className="lab">You have come through from {done.join(", from ")}.</p>}
        <p className="hands__acts">
          {way.length > 0 && <button type="button" className="btn" onClick={() => { say(""); go(way.slice(0, -1)); }}>One line back</button>}
          {way.length > 0 && <button type="button" className="btn" onClick={() => { say(""); go([]); }}>A new sheet</button>}
        </p>
      </div>
    </div>
  );
}
