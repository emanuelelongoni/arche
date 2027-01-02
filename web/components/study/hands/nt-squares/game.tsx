"use client";

import { useMemo, useState } from "react";
import { lost, meets } from "./squares";
import { own } from "./own";
import "./squares.css";

const TILES = [3, 3, 5, 7, 11, 13, 19, 23];
const NAMES = ["3", "a second 3", "5", "7", "11", "13", "19", "23"];

/** The reader builds a diameter from factors and opens the compass, until the circle meets a crossing. */
export default function Game() {
  const [on, setOn] = useState(TILES.map((_, i) => i === 0));
  const [open, setOpen] = useState(0);
  const [past, setPast] = useState<{ m: number; t: number }[]>([]);
  const m = TILES.reduce((v, q, i) => (on[i] ? v * q : v), 1);
  const n = (m * m - 1) / 4;
  const end = useMemo(() => lost(m), [m]);
  const hit = open === end ? meets(m, end) : null;
  const go = (t: number) => {
    setOpen(t);
    own.set({ m });
    if (t === end) setPast((v) => [{ m, t }, ...v.filter((w) => w.m !== m)]);
  };
  const pick = (i: number) => {
    setOn(on.map((v, j) => (i === j ? !v : v)));
    setOpen(0);
  };
  const last = Math.max(63, open);
  const u = 300 / Math.sqrt(m * m + end);
  const r = (t: number) => (u * Math.sqrt(m * m + t)) / 2;
  const round = (v: number) => `M${v} 0A${v} ${v} 0 1 0 ${-v} 0A${v} ${v} 0 1 0 ${v} 0Z`;
  let dots = "";
  const k = Math.floor(158 / u);
  if (m < 50) for (let x = -k; x <= k; x++) for (let y = -k; y <= k; y++) dots += `M${(x * u).toFixed(1)} ${(y * u).toFixed(1)}h0`;
  const at = hit ? [[1, 1], [1, -1], [-1, 1], [-1, -1]].flatMap(([s, t]) => [[s * hit[0], t * hit[1]], [s * hit[1], t * hit[0]]]) : [];
  const before = (open - 3) / 4;
  return (
    <div className="duo">
      <div>
        <svg viewBox="-160 -160 320 320" className="art" role="img" aria-label={`The circle with the diameter ${m}${open ? `, opened until the square of the diameter has grown by ${open}` : ""}`}>
          <path d={dots} className="sq__dots" style={{ strokeWidth: m < 20 ? 3.4 : 2 }} />
          <path d={round(r(0))} className="sq__start" />
          {open > 0 && <path d={round(r(open)) + round(r(0))} fillRule="evenodd" className="sq__clear" />}
          {at.map(([x, y], i) => (
            <circle key={i} cx={x * u} cy={-y * u} r={4.4} className="sq__now" />
          ))}
        </svg>
        {m >= 50 && <p className="sq__note">The squares are now too small to be drawn.</p>}
      </div>
      <div className="duo__say" style={{ "--say": "25em" } as React.CSSProperties}>
        <p>Factors of your diameter:</p>
        <div className="choose sq__tiles" role="group" aria-label="Factors of the diameter">
          {TILES.map((q, i) => (
            <button key={i} type="button" aria-label={NAMES[i]} aria-pressed={on[i]} onClick={() => pick(i)}>
              {q}
            </button>
          ))}
        </div>
        <p>
          Your diameter is <b>{m}</b>. Open the compass:
        </p>
        <p className="sq__one">
          <button type="button" disabled={open === end} onClick={() => go(open ? open + 4 : 3)}>
            to the next chance
          </button>{" "}
          <button type="button" disabled={open === end} onClick={() => go(end)}>
            until the paper hits
          </button>
        </p>
        <ol className="sq__chances" aria-label="The chances of the paper">
          {Array.from({ length: (last + 1) / 4 }, (_, i) => 4 * i + 3).map((t) => (
            <li key={t} data-is={t > open ? undefined : t === end ? "hit" : "passed"}>
              {t}
            </li>
          ))}
        </ol>
        <p className="sq__note">
          In the list of the integers they test {n + 1}, {n + 2}, {n + 3} and so on.
        </p>
        <p aria-live="polite">
          {hit ? (
            <>
              <b>Lost at {end}:</b> {n + (end + 1) / 4} = {hit[0]}² + {hit[1]}². The crossing {hit[0]} to the right and {hit[1]} above lies on the circle. {before === 1 ? "One chance has" : `${before || "No"} ${before ? "chances have" : "chance has"}`} passed before.
            </>
          ) : open ? (
            `At ${open} the circle meets no crossing, for ${n + (open + 1) / 4} is not a sum of two squares. The chance has passed.`
          ) : (
            "Nothing is opened yet."
          )}
        </p>
        {past.length > 0 && (
          <p className="sq__note">
            {past.length > 7 ? "Your last diameters" : "Your diameters"}: {past.slice(0, 7).map((v) => `${v.m} lost at ${v.t}`).join(", ")}.
          </p>
        )}
      </div>
    </div>
  );
}
