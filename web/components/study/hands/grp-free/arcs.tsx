"use client";

import { useState } from "react";
import { arcOf, next, words } from "./arcs.ts";
import { Word } from "./word";
import "./free.css";

const DEEP = 4;
const RINGS = [1, 2, 3].map(words);
const R = [62, 86, 110, 134];

/** A piece of a ring for an arc of directions. A direction and its opposite are one, so the angle is doubled. */
const piece = (w: string) => {
  const [p, q] = arcOf(w).map((t) => 2 * t);
  const [r, s] = [R[w.length - 1] - 10, R[w.length - 1] + 10];
  const more = Math.max(0, 0.012 - (q - p)) / 2;
  const at = (rad: number, t: number) => `${(150 + rad * Math.cos(t)).toFixed(2)} ${(150 - rad * Math.sin(t)).toFixed(2)}`;
  return `M${at(r, p - more)}L${at(s, p - more)}A${s} ${s} 0 0 0 ${at(s, q + more)}L${at(r, q + more)}A${r} ${r} 0 0 1 ${at(r, p - more)}Z`;
};

/** Each word in two matrices has an arc of directions, inside the arcs of all its beginnings. */
export default function Arcs() {
  const [w, put] = useState("a");
  const beginnings = [...w].map((_, i) => w.slice(0, i + 1));
  const [p, q] = w ? arcOf(w) : [0, Math.PI];
  const wide = ((q - p) * 180) / Math.PI;
  return (
    <div className="duo">
      <svg viewBox="0 0 300 300" className="art art--square nested" role="img" aria-label={`The arcs of all words with at most three letters, ring by ring. ${w ? `The arcs of the beginnings of the word are marked` : "No word is written"}`}>
        {RINGS.flat().map((v) => (
          <path key={v} className="nested__arc" d={piece(v)} />
        ))}
        {beginnings.map((v) => (
          <path key={v} className={v === w ? "nested__arc nested__arc--now" : "nested__arc nested__arc--on"} d={piece(v)} />
        ))}
        {[..."abAB"].map((c, i) => (
          <text key={c} x={150 + 34 * Math.cos((i * Math.PI) / 2)} y={156 - 34 * Math.sin((i * Math.PI) / 2)}>
            {c.toLowerCase()}
            {c < "a" && <tspan dy={-7} fontSize={12}>−1</tspan>}
          </text>
        ))}
      </svg>
      <div>
        <p className="wordline">
          <Word w={w} />
        </p>
        <div className="choose" role="group" aria-label="Go on with the word">
          {[..."abAB"].map((c) => (
            <button key={c} type="button" disabled={w.length >= DEEP || !next(w).includes(c)} onClick={() => put(w + c)}>
              <Word w={c} />
            </button>
          ))}
          <button type="button" disabled={!w} onClick={() => put(w.slice(0, -1))}>
            One letter back
          </button>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p>The inner ring shows the arcs of the four letters, the next ones those of the words with two and with three letters. A point of the circle stands for a direction in the plane, and opposite directions count as one.</p>
          {w ? <p>The arc of your word holds directions within {wide < 0.1 ? wide.toFixed(3) : wide < 2 ? wide.toFixed(2) : wide.toFixed(0)} degrees. {w.length < DEEP ? "Which three letters can follow, and why not the fourth?" : ""}</p> : <p>Write a letter.</p>}
        </div>
      </div>
    </div>
  );
}
