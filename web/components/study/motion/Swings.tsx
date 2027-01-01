"use client";

import { useState } from "react";
import { say } from "./clock";

export interface SwingsState {
  rows: [string, string][];
}
export const SWINGS: SwingsState = {
  rows: [
    ["", ""],
    ["", ""],
    ["", ""],
    ["", ""],
  ],
};
/** Times that somebody with a slow finger might find: the law for small swings, with errors of up to 0.2 s. */
const EXAMPLE: [string, string][] = [
  ["30", "11.1"],
  ["60", "15.4"],
  ["90", "19.2"],
  ["120", "21.9"],
];
/** All lengths from 5 to 400 cm and all times from 0.4 to 4 s have their place between the axes. */
const X = (cm: number) => 46 + (Math.log10(cm / 5) / Math.log10(80)) * 236;
const Y = (s: number) => 186 - ((Math.log10(s) + 0.4) / 1) * 172;

/** The straight line that fits the points best: its slope and its value at 0. */
export function line(points: [number, number][]) {
  const n = points.length;
  const mx = points.reduce((s, p) => s + p[0], 0) / n;
  const my = points.reduce((s, p) => s + p[1], 0) / n;
  const xx = points.reduce((s, p) => s + (p[0] - mx) ** 2, 0);
  if (n < 2 || xx < 1e-6) return null;
  const slope = points.reduce((s, p) => s + (p[0] - mx) * (p[1] - my), 0) / xx;
  return { slope, at: my - slope * mx };
}

/** Lengths and times that the reader has measured, on two logarithmic scales. */
export function Swings({ state, onChange }: { state?: Partial<SwingsState>; onChange?: (s: SwingsState) => void }) {
  const [rows, setRows] = useState<[string, string][]>(state?.rows ?? SWINGS.rows);
  const set = (next: [string, string][]) => (setRows(next), onChange?.({ rows: next }));
  const read = rows.map(([a, b]) => [Number(a.replace(",", ".")), Number(b.replace(",", ".")) / 10] as [number, number]);
  const good = read.map(([l, t]) => l >= 5 && l <= 400 && t >= 0.4 && t <= 4);
  const points = read.filter((_, i) => good[i]);
  const fit = line(points.map(([l, t]) => [Math.log10(l), Math.log10(t)]));
  const spread = points.length ? Math.max(...points.map((p) => p[0])) / Math.min(...points.map((p) => p[0])) : 1;
  const at = (cm: number) => 10 ** (fit!.at + fit!.slope * Math.log10(cm));
  return (
    <div className="motion" data-study="">
      <div className="motion__two">
        <table className="motion__table">
          <thead>
            <tr>
              <th scope="col">length in cm</th>
              <th scope="col">ten swings in s</th>
              <th scope="col">
                <i>g</i>, if <i>C</i> = 2π
              </th>
            </tr>
          </thead>
          <tbody>
            {rows.map((r, i) => (
              <tr key={i}>
                {[0, 1].map((k) => (
                  <td key={k}>
                    <input
                      inputMode="decimal"
                      value={r[k]}
                      aria-label={k ? `Time of ten swings in seconds, measurement ${i + 1}` : `Length in centimetres, measurement ${i + 1}`}
                      onChange={(e) => set(rows.map((q, j) => (j === i ? ((k ? [q[0], e.target.value] : [e.target.value, q[1]]) as [string, string]) : q)))}
                    />
                  </td>
                ))}
                <td>{good[i] ? say((4 * Math.PI ** 2 * read[i][0]) / 100 / read[i][1] ** 2, 1) : ""}</td>
              </tr>
            ))}
          </tbody>
        </table>
        <svg viewBox="0 0 300 226" className="fig" role="img" aria-label="The measurements on logarithmic scales, length to the right and time upwards">
          {[5, 10, 20, 50, 100, 200, 400].map((c) => (
            <g key={c}>
              <path className="h" d={`M${X(c)} 10V190`} />
              <text x={X(c)} y={206} textAnchor="middle">
                {c}
              </text>
            </g>
          ))}
          {[0.5, 1, 2, 3].map((s) => (
            <g key={s}>
              <path className="h" d={`M36 ${Y(s)}H292`} />
              <text x={30} y={Y(s) + 4} textAnchor="end">
                {s}
              </text>
            </g>
          ))}
          <text x={292} y={222} textAnchor="end">
            length in cm
          </text>
          <text x={40} y={8}>
            one swing in s
          </text>
          {fit && spread > 1.2 && (
            <svg x={36} y={10} width={256} height={180} viewBox="36 10 256 180">
              <path className="l" d={`M${X(5)} ${Y(at(5))}L${X(400)} ${Y(at(400))}`} />
            </svg>
          )}
          {points.map(([l, t], i) => (
            <circle key={i} className="a" cx={X(l)} cy={Y(t)} r={4.5} />
          ))}
        </svg>
      </div>
      <p className="motion__say" aria-live="polite">
        {fit && spread > 1.2 ? (
          <>
            The slope is <b>{say(fit.slope, 2)}</b>. {points.length < 3 ? "Two points always lie on a line. Take a third length." : spread < 2.5 ? "The lengths are close together, so the slope is uncertain. Take a much shorter or longer thread." : "With the same angle and the same g each time, and if nothing else matters, units promise 0.5."}
          </>
        ) : (
          "Enter at least two lengths between 5 and 400 cm, the longest more than 1.2 times the shortest, each with the time of ten swings, between 4 and 40 s."
        )}
      </p>
      <p className="motion__do">
        <button type="button" onClick={() => set(EXAMPLE)}>
          Fill in an example
        </button>
        <span>Its times are invented: the law, with the errors of a slow finger. Nothing you enter here is kept when you leave the page.</span>
      </p>
    </div>
  );
}
