"use client";

import { useState } from "react";
import { Choose, Mixed, Scrub } from "../kit";
import { flags, GROUPS, turnsOver, type P2 } from "./plane";
import "./centres.css";

const [W, H, S] = [4, 3, 110];
const [X0, Y0] = [0.12, 0.09];
const at = ([x, y]: P2) => `${(S * x).toFixed(1)} ${(S * (H - y)).toFixed(1)}`;
/** A flag with its foot at a point: a pole and a cloth to the right, the whole turned over if so. */
const flag = ([x, y]: P2, over: boolean) => {
  const s = over ? -1 : 1;
  return `M${at([x, y])}L${at([x, y + s * 0.3])}L${at([x + 0.22, y + s * 0.22])}L${at([x, y + s * 0.14])}Z`;
};

/** Three patterns with one reflection. Reflect them in a level line, push them along it, and compare. */
export default function Patterns() {
  const [i, go] = useState(0);
  const [h, lift] = useState(1);
  const [s, push] = useState(0);
  const g = GROUPS[i];
  const all = flags(g, X0, Y0, W, H);
  const fits = turnsOver(g, h, s);
  return (
    <>
      <Choose names={["Rows below each other", "Tracks", "Rows moved by a half"]} at={i} on={(j) => (go(j), push(0))} label="Pattern" />
      <svg viewBox={`0 0 ${W * S} ${H * S}`} className="art flags" role="img" aria-label={fits ? "The moved flags cover the old ones" : "The moved flags do not cover the old ones"}>
        {all.map((f, k) => (
          <path key={k} d={flag(f.at, f.over)} />
        ))}
        {all.map((f, k) => (
          <path key={k} className="moved" d={flag([f.at[0] + s, 2 * h - f.at[1]], !f.over)} />
        ))}
        <path className="level" d={`M0 ${S * (H - h)}H${W * S}`} />
      </svg>
      <p>
        Reflect all flags in the line at the height <Scrub value={h} min={0.5} max={2.5} step={0.5} px={30} label="Height of the line" show={(v) => <Mixed v={v} />} on={lift} /> and push them along it by <Scrub value={s} min={0} max={2} step={0.5} px={30} label="Shift along the line" show={(v) => <Mixed v={v} />} on={push} />.
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "4em" } as React.CSSProperties}>
        <p>{fits ? (s ? `The pattern falls on itself. Done twice, this is a shift by ${2 * s}.` : "The pattern falls on itself. The line is a mirror.") : "The outlines do not cover the flags."}</p>
      </div>
    </>
  );
}
