"use client";

import { useState, type CSSProperties } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { wait } from "./positive";
import "./positive.css";

/** Two stations, four trips: the departures, and the round trip that sets the pace. */
export default function OwnTimetable() {
  const [b, set] = useState([[2, 5], [3, 3]]);
  const [late, delay] = useState(0);
  const runs = [[Math.max(0, -late), Math.max(0, late)]];
  while (runs.length < 9 || Math.min(...runs.at(-1)!) <= 38) runs.push(wait(b, runs.at(-1)!));
  const means: [string, number][] = [["round at A", b[0][0]], ["round at B", b[1][1]], ["from A to B and back", (b[0][1] + b[1][0]) / 2]];
  const pace = Math.max(...means.map((m) => m[1])), at = (t: number) => (30 + t * 10).toFixed(1);
  const pull = (i: number, j: number, label: string) => <Scrub value={b[i][j]} min={1} max={9} label={label} on={(v) => set(b.map((r, k) => (k === i ? r.map((a, l) => (l === j ? v : a)) : r)))} />;
  return (
    <>
      <p>Pull the minutes of the four trips, and the first departure at B.</p>
      <div className="table-of" style={{ "--n": 3 } as CSSProperties}>
        <span /><span className="head">from A</span><span className="head">from B</span>
        <span className="head">to A</span>{pull(0, 0, "round at A")}{pull(0, 1, "from B to A")}
        <span className="head">to B</span>{pull(1, 0, "from A to B")}{pull(1, 1, "round at B")}
      </div>
      <p className="line-of">The first train at B leaves <Scrub value={late} min={-6} max={6} label="minutes after the first train at A" on={delay} /> minutes after the first one at A.</p>
      <svg viewBox="0 0 420 130" className="art" role="img" aria-label={`Departures at A: ${runs.map((r) => r[0]).filter((t) => t <= 38).join(", ")}. Departures at B: ${runs.map((r) => r[1]).filter((t) => t <= 38).join(", ")}.`}>
        {["A", "B"].map((s, i) => (
          <g key={s}>
            <text className="pos-text pos-text--wide" x={12} y={38 + i * 50}>{s}</text>
            <path className="pos-axis" d={`M26 ${32 + i * 50}H414`} />
            {runs.filter((r) => r[i] <= 38).map((r, k) => <circle key={k} className={i ? "pos-fill-b" : "pos-fill-a"} cx={at(r[i])} cy={32 + i * 50} r={5} />)}
          </g>
        ))}
        {[0, 10, 20, 30].map((t) => <text key={t} className="pos-text pos-text--wide" x={at(t)} y={118}>{t}</text>)}
      </svg>
      <div aria-live="polite">
        <p>Minutes from one departure to the next, at A: {runs.slice(1, 9).map((r, k) => r[0] - runs[k][0]).join(", ")}, … and at B: {runs.slice(1, 9).map((r, k) => r[1] - runs[k][1]).join(", ")}, …</p>
        <p>The minutes per trip are {means.map(([n, v]) => `${dec(v, v % 1 ? 1 : 0)} for the ${n.replace("from A to B and back", "way from A to B and back")}`).join(", ")}. The greatest of them is {dec(pace, pace % 1 ? 1 : 0)}.</p>
      </div>
    </>
  );
}
