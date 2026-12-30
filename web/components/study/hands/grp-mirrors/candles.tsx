"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { back, images, lines } from "./candles.ts";
import "./mirrors.css";

const ANGLES = [60, 72, 45, 90, 80, 50];
const spot = (t: number, r: number) => [150 + r * Math.cos((t * Math.PI) / 180), 150 - r * Math.sin((t * Math.PI) / 180)];

/** A candle between two mirrors, and its images, round by round. */
export default function Candles() {
  const [a, open] = useState(60);
  const [t, move] = useState(17);
  const [k, more] = useState(0);
  const [all, show] = useState(false);
  const set = (x: number) => (open(x), move(Math.min(t, x - 1)), more(0), show(false));
  const rounds = images(a, t, k);
  const n = rounds.flat().length;
  const done = images(a, t, k + 1).flat().length === n;
  const m = back(a);
  const on = lines(a).some((l) => Math.abs(l - t) < 1e-9);
  return (
    <>
      <Choose names={ANGLES.map((x) => `${x}°`)} at={ANGLES.indexOf(a)} on={(i) => set(ANGLES[i])} label="The angle between the mirrors" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square kaleido" role="img" aria-label={`Two mirrors at an angle of ${a} degrees, and ${n} candles`}>
          {all && lines(a).map((l) => <path key={l} className="kaleido__hidden" d={`M${spot(l, 146).join(" ")}L${spot(l + 180, 146).join(" ")}`} />)}
          {[0, a].map((l) => <path key={l} className="kaleido__mirror" d={`M${spot(l, 146).join(" ")}L${spot(l + 180, 146).join(" ")}`} />)}
          {rounds.map((r, i) => r.map((x) => <circle key={x} className={i ? (i % 2 ? "kaleido__odd" : "kaleido__even") : "kaleido__first"} cx={spot(x, 112)[0]} cy={spot(x, 112)[1]} r={i ? 6.5 : 8.5} />))}
        </svg>
        <div>
          <p>
            The mirrors form an angle of <Scrub value={a} min={5} max={175} label="The angle between the mirrors in degrees" show={(v) => `${v}°`} on={set} />. The candle stands <Scrub value={t} min={1} max={a - 1} label="The angle from the first mirror to the candle in degrees" show={(v) => `${v}°`} on={(v) => (move(v), more(0))} /> from the first one.
          </p>
          <div className="choose">
            <button type="button" disabled={done} onClick={() => more(k + 1)}>Reflect again</button>
            <button type="button" disabled={done} onClick={() => more(999)}>Until nothing new appears</button>
            <button type="button" disabled={k === 0} onClick={() => more(0)}>Begin again</button>
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
            <p><b>{n}</b> {n === 1 ? "candle" : "candles"}.</p>
            {done && <p>Nothing new appears. {on ? "The candle stands on a mirror that was hidden, so its images fall together in pairs." : `The turn by ${2 * a}° is back after ${m} steps.`}</p>}
          </div>
          {done && (
            <div className="choose">
              <button type="button" aria-pressed={all} onClick={() => show(!all)}>Show all mirrors</button>
            </div>
          )}
        </div>
      </div>
    </>
  );
}
