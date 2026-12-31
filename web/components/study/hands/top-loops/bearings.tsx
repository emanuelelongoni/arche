"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { NOTES, VOYAGES, sums } from "./voyages";
import "./bearings.css";

const [CX, CY, R] = [155, 170, 105];
const [L, W, Y0, H] = [330, 270, 170, 62];
const S = Array.from({ length: 481 }, (_, i) => i / 480);

/** Notes of the direction on a voyage, and the angle that one gets from them. */
export default function Bearings() {
  const [v, setV] = useState(1);
  const [n, setN] = useState(0);
  const { angle, far } = VOYAGES[v];
  const at = (s: number) => {
    const a = 2 * Math.PI * angle(s);
    return [CX + R * far(s) * Math.cos(a), CY - R * far(s) * Math.sin(a)];
  };
  const times = Array.from({ length: NOTES[n] + 1 }, (_, k) => k / NOTES[n]);
  const got = sums(v, NOTES[n]);
  const end = got[NOTES[n]];
  const known = got.filter((g): g is number => g !== null);
  const truth = Math.round(angle(1));
  const G = (s: number, a: number) => `${(L + W * s).toFixed(1)} ${(Y0 - H * a).toFixed(1)}`;
  return (
    <>
      <p>A boat goes around the lighthouse. The keeper notes the direction at the start, at the end, and between them at equal intervals, and then adds the short angles from note to note.</p>
      <Choose names={VOYAGES.map((x) => x.name)} at={v} on={setV} label="The voyage" />
      <Choose names={NOTES.map((x) => `${x + 1} notes`)} at={n} on={setN} label="How many notes" />
      <svg viewBox="0 0 640 340" className="art bearings" role="img" aria-label="The voyage with its notes, and the angle as a function of the time">
        <path className="way" d={`M${S.map((s) => at(s).map((c) => c.toFixed(1)).join(" ")).join("L")}`} />
        <path className="notes" d={`M${times.map((s) => at(s).map((c) => c.toFixed(1)).join(" ")).join("L")}`} />
        {times.slice(0, -1).map((s) => (
          <circle key={s} className="note" cx={at(s)[0]} cy={at(s)[1]} r="4.5" />
        ))}
        <circle className="light" cx={CX} cy={CY} r="7" />
        {[-2, -1, 0, 1, 2].map((k) => (
          <g key={k}>
            <path className="guide" d={`M${L} ${Y0 - H * k}h${W}`} />
            <text x={L - 10} y={Y0 - H * k + 6} textAnchor="end">
              {dec(k, 0)}
            </text>
          </g>
        ))}
        <path className="way" d={`M${S.map((s) => G(s, angle(s))).join("L")}`} />
        <path className="notes" d={`M${known.map((g, k) => G(times[k], g)).join("L")}`} />
        {known.map((g, k) => (
          <circle key={k} className="note" cx={L + W * times[k]} cy={Y0 - H * g} r="3.5" />
        ))}
        <text x={L + W / 2} y={328} textAnchor="middle">
          angle, in full turns
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        <p className="big">
          True turns: {dec(truth, 0)}. {end === null ? "The keeper cannot say." : `The keeper’s sum: ${dec(end, 0)}.`}
        </p>
        <p>
          {end === null
            ? "Two neighbouring notes are exactly opposite, and there is no short angle between them."
            : Math.round(end) !== truth
              ? "Between two notes the boat has made more than half a turn, and the notes do not show it."
              : known.some((g, k) => Math.abs(g - angle(times[k])) > 1e-6)
                ? "The number is right, but the first and the last short angle are not. Each of them misses a whole turn, in opposite directions, and the two errors cancel."
                : "The short angles are the true ones here."}
        </p>
      </div>
    </>
  );
}
