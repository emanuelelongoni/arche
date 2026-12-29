"use client";

import { useState } from "react";
import { APART, PLACES, quarrels } from "../../lib/days/clocks";

// Every 45 degrees, eastward from Greenwich.
const NAMES = ["Greenwich", "Baghdad", "Dhaka", "Kyoto", "Taveuni", "Sitka", "New Orleans", "São Paulo"];
const WEEK = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"];
const NOON = 5 * 24 + 12; // Friday, twelve o'clock
const START = NAMES.map((_, i) => NOON + i * APART);
const R = 37;
const on = (i: number, r: number) => {
  const a = ((i - 2) * 2 * Math.PI) / PLACES;
  return [50 + r * Math.cos(a), 50 + r * Math.sin(a)];
};
const day = (h: number) => WEEK[((Math.floor(h / 24) % 7) + 7) % 7];
const hour = (h: number) => `${String(((h % 24) + 24) % 24).padStart(2, "0")}:00`;

/** Eight clocks round the Earth. Each may be set, and no setting makes all neighbours agree. */
export function Clocks() {
  const [hours, set] = useState(START);
  const [at, choose] = useState(7);
  const wrong = quarrels(hours);
  const change = (by: number) => set(hours.map((h, i) => (i === at ? h + by : h)));
  const total = wrong.reduce((a, b) => a + b, 0);
  return (
    <figure className="clocks">
      <div className="clocks__ring">
        <svg viewBox="0 0 100 100" aria-hidden="true">
          {wrong.map((w, i) => {
            const [x, y] = on(i, R);
            const [u, v] = on(i + 1, R);
            return <path key={i} d={`M${x} ${y}A${R} ${R} 0 0 1 ${u} ${v}`} className={w ? "is-wrong" : ""} />;
          })}
        </svg>
        {NAMES.map((name, i) => {
          const [x, y] = on(i, R);
          return (
            <button key={name} type="button" aria-pressed={i === at} onClick={() => choose(i)} style={{ left: `${x}%`, top: `${y}%` }}>
              <small>{name}</small>
              <b>{hour(hours[i])}</b>
              <small>{day(hours[i])}</small>
            </button>
          );
        })}
        {wrong.map((w, i) => {
          const [x, y] = on(i + 0.5, R + 5);
          return w ? (
            <span key={i} style={{ left: `${x}%`, top: `${y}%` }}>
              {w > 0 ? w : `−${-w}`} h
            </span>
          ) : null;
        })}
        <div className="clocks__middle">
          <p role="status">
            Sum of all the numbers: <b>{total} hours</b>
          </p>
          <div>
            <button type="button" onClick={() => change(-APART)} aria-label={`Set ${NAMES[at]} three hours back`}>
              −3 h
            </button>
            <button type="button" onClick={() => change(APART)} aria-label={`Set ${NAMES[at]} three hours forward`}>
              +3 h
            </button>
          </div>
        </div>
      </div>
      <figcaption>
        Imagine eight places at equal distances round the Earth, roughly where these towns lie. By the sun, each is three hours ahead of its neighbour to the west. A red number says how many hours are missing between two neighbours, with a minus if there are too many. It counts whole weeks too, though a clock then shows the same day and hour again. Choose a clock and set it. Can you get rid of the red?{" "}
        <button type="button" onClick={() => set(START)}>
          Begin again
        </button>
      </figcaption>
    </figure>
  );
}
