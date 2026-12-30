"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { split } from "./skew";
import "../lin-wedge/wedge.css";

const N = 6;
const at = (i: number) => [Math.sin((2 * Math.PI * i) / N) * 82, -Math.cos((2 * Math.PI * i) / N) * 82];
const made = (lines: string) => {
  const A = Array.from({ length: N }, () => Array<number>(N).fill(0));
  for (const l of lines.split(" ")) A[+l[0]][+l[1]] = A[+l[1]][+l[0]] = 1;
  return A;
};
const FIRST = made("01 12 23 34 45 50 14");

/** A graph as an alternating matrix over the field with two elements. The reader draws lines and splits off pairs. */
export default function Graph() {
  const [A, put] = useState(FIRST);
  const [mode, setMode] = useState(0);
  const [held, hold] = useState<number | null>(null);
  const [gone, setGone] = useState<number[][]>([]);
  const [note, say] = useState("");
  const out = gone.flat();
  const left = A.flat().some(Boolean);
  const again = (B: number[][]) => (put(B), setGone([]), hold(null), say(""));
  const press = (i: number) => {
    if (out.includes(i)) return;
    say("");
    if (held === null) return hold(i);
    hold(null);
    if (held === i) return;
    if (mode) {
      if (!A[held][i]) return say("These two are not joined, so they are no pair.");
      put(split(A, held, i));
      setGone([...gone, [held, i]]);
    } else put(A.map((r, x) => r.map((v, y) => ((x === i && y === held) || (x === held && y === i) ? 1 - v : v))));
  };
  return (
    <>
      <Choose names={["draw or erase lines", "split off pairs"]} at={mode} on={(m) => (setMode(m), hold(null), say(""))} label="What a press on two points does" />
      <div className="duo">
        <svg viewBox="-112 -104 224 208" className="lw" style={{ maxWidth: 330 }} role="group" aria-label="A graph with six points">
          {gone.map(([e, f]) => <path key={`${e}${f}`} className="f" strokeDasharray="4 5" d={`M${at(e)}L${at(f)}`} />)}
          {A.flatMap((r, i) => r.map((v, j) => v > 0 && i < j && <path key={`${i}${j}`} className="l" d={`M${at(i)}L${at(j)}`} />))}
          {A.map((r, i) => (
            <g key={i} role="button" tabIndex={0} aria-pressed={held === i} aria-disabled={out.includes(i) || undefined} aria-label={`Point ${i + 1}${out.includes(i) ? ", split off" : `, joined to ${r.flatMap((v, j) => (v ? [j + 1] : [])).join(", ") || "no point"}`}`} onClick={() => press(i)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), press(i))}>
              <circle cx={at(i)[0]} cy={at(i)[1]} r={16} fill="transparent" />
              <circle cx={at(i)[0]} cy={at(i)[1]} r={8} className={held === i ? "b" : out.includes(i) ? "n" : "a"} />
            </g>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite">
          <p>{note || (held === null ? "Press a point, and then a second one." : `Point ${held + 1} is chosen.`)}</p>
          <p>Pairs split off: {gone.length ? gone.map((g) => g.map((x) => x + 1).join(" and ")).join(", ") : "none yet"}.</p>
          <p className="big">{left ? "Some points still see each other." : `Rank ${2 * gone.length}`}</p>
          <p>{!left && "Try other pairs, or another graph. Does the number of pairs change?"}</p>
          <p><button type="button" className="btn" onClick={() => again(FIRST)}>Begin again</button> <button type="button" className="btn" onClick={() => again(A.map((r) => r.map(() => 0)))}>No lines</button></p>
        </div>
      </div>
    </>
  );
}
