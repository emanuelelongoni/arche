"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { chain, closes } from "./pushes";
import "./rates.css";

/** How many hundredths of a full turn lie between two puffs. */
const GIVEN = [
  { name: "once in each turn", every: 100 },
  { name: "a tenth too late", every: 110 },
  { name: "a little too late", every: 102 },
  { name: "twice in each turn", every: 50 },
];
const [CX, CY, ROOM] = [230, 175, 145];
const MOST = 60;

/** The reader's rhythm of puffs, as a chain of equal arrows, and the width of the swing after them. */
export default function OwnPuffs() {
  const [{ every, n, loses }, put] = useState({ every: 110, n: 6, loses: false });
  const set = (s: Partial<{ every: number; n: number; loses: boolean }>) => put((o) => ({ ...o, ...s }));
  const q = loses ? 0.95 ** (every / 100) : 1;
  const late = every / 100;
  const links = chain(n, late, q);
  const wide = Math.hypot(...links[n]);
  /** The scale is chosen for the whole chain, so that it does not jump while the number of puffs is changed. */
  const all = Array.from({ length: MOST }, (_, k) => chain(k + 1, late, q));
  const reach = Math.max(...all.flatMap((c) => c.map(([x, y]) => Math.hypot(x - c[c.length - 1][0] / 2, y - c[c.length - 1][1] / 2))));
  const s = Math.min(60, ROOM / reach);
  const [mx, my] = [links[n][0] / 2, links[n][1] / 2];
  const at = ([x, y]: [number, number]) => `${(CX + (x - mx) * s).toFixed(1)} ${(CY - (y - my) * s).toFixed(1)}`;
  const round = closes(every);
  const nothing = wide < 1e-9;
  const facing = every % 100 === 50;
  const largest = round === null ? null : 1 / Math.sin(Math.PI * (Math.abs(every % 100) / 100));
  return (
    <>
      <p>
        A puff comes every <Scrub value={every} min={50} max={150} px={6} label="Full turns between two puffs, in hundredths" show={(v) => dec(v / 100)} on={(v) => set({ every: v })} /> full turns of the hammer. Each arrow is one puff, and all have been turned to the moment of the last one.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.every === every)} on={(i) => set({ every: GIVEN[i].every })} label="A rhythm to begin with" />
      <div className="duo">
        <svg viewBox="0 0 460 350" className="art art--square" role="img" aria-label={`A chain of ${n} arrows. The distance between its ends is ${dec(wide)} arrows.`}>
          <path className="law" style={{ strokeWidth: 2 }} d={`M${links.map(at).join("L")}`} />
          {links.map((p, i) => i > 0 && i < n && <circle key={i} cx={at(p).split(" ")[0]} cy={at(p).split(" ")[1]} r={3} className="weight" />)}
          {!nothing && <path className="hop hop-b" d={`M${at(links[0])}L${at(links[n])}`} />}
          <circle cx={at(links[0]).split(" ")[0]} cy={at(links[0]).split(" ")[1]} r={6} className="unknown" />
          <circle cx={at(links[n]).split(" ")[0]} cy={at(links[n]).split(" ")[1]} r={6} className="dot-b" />
        </svg>
        <div>
          <label className="zoom">
            Puffs
            <input type="range" min={1} max={MOST} value={n} aria-valuetext={`${n} ${n === 1 ? "puff" : "puffs"}`} onChange={(e) => set({ n: Number(e.target.value) })} />
          </label>
          <Choose names={["no friction", "each turn loses 5 percent"]} at={loses ? 1 : 0} on={(i) => set({ loses: i === 1 })} label="Friction" />
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            <p className="big">
              {nothing ? `After ${n} puffs the hammer is at rest again.` : `After ${n} ${n === 1 ? "puff" : "puffs"} the swing is ${dec(wide)} times as wide as after one.`}
            </p>
            <p>
              {n === 1
                ? "One puff, one arrow. The next puffs show what the rhythm does."
                : loses
                ? round === null
                  ? "All arrows lie in one line, and the older ones have shrunk. However many you blow, the width stays below 20."
                  : facing
                    ? "The arrows point to and fro on one line, and the older ones have shrunk."
                    : "The older arrows have shrunk, so the chain winds up."
                : round === null
                  ? "All arrows lie in one line. Each puff adds one more."
                  : facing
                    ? "Each puff undoes the one before. The swing never gets wider than after one puff."
                    : `The chain bends round. It is closed after ${round} puffs, and the swing never gets wider than ${dec(largest!)} times one puff.`}
            </p>
          </div>
        </div>
      </div>
    </>
  );
}
