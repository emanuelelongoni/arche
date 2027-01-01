"use client";

import { useState } from "react";
import { say } from "./clock";

export interface DecksState {
  /** The velocity that the observer adds to everything, in metres per second. */
  w: number;
}
export const DECKS: DecksState = { w: 0 };
const T = 5;
const X = (x: number) => 150 + x * 5.2;
const Y = (t: number) => 196 - t * 36;
/** Places as somebody sees them who sits in a steady train: the seat, a tree outside, a car beside the track whose velocity grows by 1.6 in each second. */
const BODIES = [
  { name: "the seat", at: () => 0, v: () => 0 },
  { name: "a tree", at: (t: number) => 5 - 3 * t, v: () => -3 },
  { name: "a car", at: (t: number) => -12 + 0.8 * t * t, v: (t: number) => 1.6 * t },
];

/** Three bodies and two pairs of events, for observers with different velocities. */
export function Decks({ state, onChange }: { state?: Partial<DecksState>; onChange?: (s: DecksState) => void }) {
  const [w, setW] = useState(state?.w ?? DECKS.w);
  const path = (at: (t: number) => number) => Array.from({ length: 26 }, (_, i) => (i * T) / 25).map((t, i) => `${i ? "L" : "M"}${X(at(t) + w * t).toFixed(1)} ${Y(t).toFixed(1)}`).join("");
  const place = (x: number, t: number) => ({ cx: X(x + w * t), cy: Y(t) });
  const label = (name: string, at: (t: number) => number, t: number, dx: number) => (
    <text x={X(at(t) + w * t) + dx} y={Y(t) + 4} textAnchor={dx < 0 ? "end" : "start"}>
      {name}
    </text>
  );
  return (
    <div className="motion" data-study="">
      <div className="motion__set">
        <label className="motion__slide">
          <span>
            your velocity, seen from the train: <b>{say(-w, 1)}</b> m/s
          </span>
          <input
            type="range"
            min={-3}
            max={3}
            step={0.5}
            value={-w}
            onChange={(e) => {
              setW(-Number(e.target.value) || 0);
              onChange?.({ w: -Number(e.target.value) || 0 });
            }}
          />
        </label>
      </div>
      <svg viewBox="0 0 300 222" className="fig" role="img" aria-label="Events on a line, with the place to the right and the time upwards">
        {[0, 1, 2, 3, 4, 5].map((t) => (
          <g key={t}>
            <path className="h" d={`M24 ${Y(t)}H296`} />
            <text x={18} y={Y(t) + 4} textAnchor="end">
              {t}
            </text>
          </g>
        ))}
        <path className="l" style={{ strokeWidth: 2.4 }} d={path(BODIES[0].at)} />
        <path className="l" d={path(BODIES[1].at)} />
        <path className="x" d={path(BODIES[2].at)} />
        {label("seat", BODIES[0].at, 4.6, 6)}
        {label("tree", BODIES[1].at, 3.5, -6)}
        {label("car", BODIES[2].at, 2.5, -6)}
        <circle className="a" r={4.5} {...place(0, 1)} />
        <circle className="a" r={4.5} {...place(0, 4)} />
        <circle className="b" r={4.5} {...place(8, 3)} />
        <circle className="b" r={4.5} {...place(16, 3)} />
        <text x={24} y={216}>
          time upwards in s, place to the right in m
        </text>
      </svg>
      <table className="motion__table">
        <thead>
          <tr>
            <td />
            <th scope="col">you find</th>
          </tr>
        </thead>
        <tbody>
          <tr>
            <th scope="row">velocity of the seat, of the tree</th>
            <td>
              {say(w)}, {say(-3 + w)}
            </td>
          </tr>
          <tr>
            <th scope="row">velocity of the tree minus that of the seat</th>
            <td>
              <b>−3</b>
            </td>
          </tr>
          <tr>
            <th scope="row">change of the car’s velocity in each second</th>
            <td>
              <b>+1.6</b>
            </td>
          </tr>
          <tr>
            <th scope="row">
              <i className="motion__dot" data-pale="" /> shift between two bolts of lightning, both at 3 s
            </th>
            <td>
              <b>8</b>
            </td>
          </tr>
          <tr>
            <th scope="row">
              <i className="motion__dot" /> shift between two sandwiches, at 1 s and 4 s
            </th>
            <td>{say(3 * w)}</td>
          </tr>
        </tbody>
      </table>
    </div>
  );
}
