"use client";

import { useId, useState } from "react";
import { Choose } from "../kit";
import { about, dec } from "../numbers";
import { averages, DEEPEST, DRIVES, span, verdict } from "./halves";
import "./deriv.css";

const [C, R, TALL] = [230, 200, 0.7];
const clock = (t: number) => {
  const s = t * 60;
  const m = Math.floor(s / 60 + 1e-12);
  const rest = s - 60 * m;
  const whole = Math.abs(rest - Math.round(rest)) < 1e-9;
  return `${Math.abs(rest - Number(rest.toFixed(2))) < 1e-9 ? "" : "about "}12:${String(m).padStart(2, "0")}:${(whole ? String(Math.round(rest)) : rest.toFixed(2)).padStart(whole ? 2 : 5, "0")}`;
};

/** Which half do you keep? The reader hunts for the speeding through shorter and shorter spans. */
export default function Chase() {
  const [i, setI] = useState(0);
  const [path, setPath] = useState<number[]>([]);
  const clip = useId();
  const drive = DRIVES[i];
  const [u, v] = span(path);
  const [mid, half] = [(u + v) / 2, (v - u) / 2];
  const level = (drive.way(u) + drive.way(v)) / 2;
  const X = (t: number) => C + ((t - mid) / half) * R;
  const Y = (km: number) => C - ((km - level) / (2.5 * half)) * R * TALL;
  const at = (t: number) => `${X(t).toFixed(1)} ${Y(drive.way(t)).toFixed(1)}`;
  const all = averages(drive, path);
  const seconds = 120 * half;
  const metres = (drive.way(v) - drive.way(u)) * 1000;
  const done = path.length === DEEPEST;
  return (
    <>
      <p>Hunt for a moment at which this car was too fast. Each time keep one half.</p>
      <Choose names={DRIVES.map((d) => d.name)} at={i} on={(j) => (setI(j), setPath([]))} label="The car" />
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label={`The way of the car from ${clock(u)} to ${clock(v)}, and a dashed line with the slope 150`}>
          <clipPath id={clip}>
            <rect x={C - R} y={C - R} width={2 * R} height={2 * R} />
          </clipPath>
          <rect className="pane-edge" x={C - R} y={C - R} width={2 * R} height={2 * R} />
          <g clipPath={`url(#${clip})`}>
            <path className="guide" d={`M${C} ${C - R}V${C + R}`} />
            <path className="goal dashed" d={`M${C - R} ${C + R * TALL}L${C + R} ${C - R * TALL}`} />
            <path className="hop hop-a" d={`M${Array.from({ length: 161 }, (_, j) => at(u + ((v - u) * j) / 160)).join("L")}`} />
          </g>
          <circle className="dot-a" cx={C} cy={Y(drive.way(mid)).toFixed(1)} r={7} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "24em" } as React.CSSProperties}>
          <p className="hands__acts">
            <button type="button" className="chase-half" disabled={done} onClick={() => setPath([...path, 0])}>
              First half
            </button>
            <button type="button" className="chase-half" disabled={done} onClick={() => setPath([...path, 1])}>
              Second half
            </button>
            <button type="button" className="chase-back" disabled={!path.length} onClick={() => setPath(path.slice(0, -1))}>
              One step back
            </button>
          </p>
          <p>
            From {clock(u)} to {clock(v)}, {about(seconds, 2).replace(/\.?0+$/, "")} seconds and {metres >= 1000 ? `${about(metres / 1000, 2)} kilometres` : `${about(metres, 1)} metres`}:
          </p>
          <p className="big">{about(all.at(-1)!, 1).replace(/\.0$/, "")} kilometres an hour on average</p>
          <p>{verdict(i, path)}</p>
          <p className="chase-row">{all.map((a) => dec(a, 1)).join(" → ")}</p>
        </div>
      </div>
      <p className="cap chase-cap">The time goes to the right, the way upwards. The dashed line has the slope 150. The window always shows the whole span, and both directions are magnified alike.</p>
    </>
  );
}
