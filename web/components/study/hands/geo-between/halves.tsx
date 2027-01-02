"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { LAMPS, NAMES, PARTS, alike, colour, together, type Light } from "./lights";
import { mine } from "./mine";
import { SplitField, differ } from "./split-field";
import "./between.css";

const shown = (d: Light) => `(${d.join(", ")})`;
const MATCH: Light[] = [[4, 3, 3], [1, 5, 4]];
const CARRY: Light[] = [[1, 5, 4], [8, 1, 1], [5, 5, 0]];
const parts = (v: { name: string; n: number }[]) => v.map((p) => `${p.n} ${p.n === 1 ? "part" : "parts"} ${p.name}`).join(", ").replace(/, ([^,]*)$/, " and $1");

/** A light on the left and three lamps to mix on the right (`match`), or on either side (`carry`). */
export default function Halves({ show = "match" }: { show?: "match" | "carry" }) {
  const [first, set] = useState<{ d: Light; n: number[] }>({ d: MATCH[0], n: [1, 1, 1] });
  const own = mine.use();
  const carry = show === "carry";
  const { d, n } = carry ? own : first;
  const beside = carry ? own.left : [false, false, false];
  const change = (c: { d?: Light; n?: number[]; left?: boolean[] }) => (carry ? mine.set(c) : set({ d, n, ...c }));
  const on = (l: boolean) => [0, 1, 2].filter((i) => beside[i] === l && n[i] > 0).map((i) => ({ name: NAMES[i], light: LAMPS[i], n: n[i] }));
  const here = [{ name: "D", light: d, n: PARTS }, ...on(true)];
  const [left, right] = [together(here), together(on(false))];
  const same = alike(left, right);
  const choices = carry ? CARRY : MATCH;
  return (
    <>
      <p>{carry ? `Each lamp may now stand on either side. Four parts of D = ${shown(d)} shine on the left. Make the halves alike.` : "Pull the amounts of the three lamps until the right half looks like the left one."}</p>
      <Choose names={choices.map((c) => `D = ${shown(c)}`)} at={choices.findIndex((c) => String(c) === String(d))} on={(i) => change({ d: choices[i] })} label="The light on the left" />
      <div className="duo">
        <SplitField left={left} right={right} />
        <div className="duo__say">
          <div className="geo-lamps">
            {LAMPS.map((l, i) => (
              <div key={i}>
                <span className="geo-swatch" style={{ background: colour(l) }} />
                <span>
                  <i>{NAMES[i]}</i> = {shown(l)}
                </span>
                <Scrub value={n[i]} min={0} max={12} label={`The amount of ${NAMES[i]}`} on={(v) => change({ n: n.map((o, j) => (j === i ? v : o)) })} />
                {carry && <Choose names={["left", "right"]} at={beside[i] ? 0 : 1} on={(k) => change({ left: beside.map((o, j) => (j === i ? k === 0 : o)) })} label={`The side of ${NAMES[i]}`} />}
              </div>
            ))}
          </div>
          <div aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties} className="geo-say">
            <p className="big">{same ? "The two halves are alike." : differ(left, right)}</p>
            {same && <p>{carry ? `${parts(here)} give the same colour as ${parts(on(false))}.` : `On the right, ${parts(on(false))} give the colour D.`}</p>}
          </div>
        </div>
      </div>
    </>
  );
}
