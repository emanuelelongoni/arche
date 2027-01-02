"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { dec } from "../numbers";
import type { C } from "./leash";
import { LETTERS, START, STEPS, around, ends, follow, loop } from "./roots";
import "./nails.css";

const Z = ([x, y]: C) => [150 + 58 * x, 135 - 58 * y];
const V = ([x, y]: C) => [470 + 33 * x, 135 - 33 * y];
const [L, W, Y] = [60, 520, 330];
const PART = 24;
const PLACES = ["0", "√3", "−√3"];
const MOST = 8;
const line = (p: number[][]) => `M${p.map((q) => q.map((c) => c.toFixed(1)).join(" ")).join("L")}`;

/** Loops around two nails, and the three roots that follow them. */
export default function Nails() {
  const [word, setWord] = useState<number[]>([0]);
  const [at, setAt] = useState(PART);
  const svg = useRef<SVGSVGElement>(null);
  const last = word.length * PART;
  const now = Math.min(at, last);
  const put = (w: number[]) => (setWord(w), setAt(w.length * PART));
  const move = (n: number) => setAt(Math.min(last, Math.max(0, Math.round(n))));
  // the letter that is being walked, and the places of the roots before it
  const k = word.length ? Math.min(word.length - 1, Math.floor(now / PART)) : 0;
  const before = ends(word.slice(0, k));
  const ways = word.length ? follow(word[k], START) : START.map((s) => [s]);
  const step = word.length ? Math.round(((now - k * PART) * STEPS) / PART) : 0;
  const w: C = word.length ? loop(word[k], step / STEPS) : [0, 0];
  const end = ends(word);
  const [p, q] = around(word);
  const moved = end.some((e, i) => e !== i);
  return (
    <>
      <p>Put loops one after another. On the right w goes around the nails at 2 and −2. On the left the three roots of z³ − 3z = w follow. Each has its own shape.</p>
      <div className="choose" role="group" aria-label="Add a loop">
        {LETTERS.map((name, i) => (
          <button key={name} type="button" disabled={word.length >= MOST} onClick={() => put([...word, i])}>
            {name}
          </button>
        ))}
        <button type="button" onClick={() => put([0, 1, 2, 3])}>
          the cord
        </button>
        <button type="button" onClick={() => put([])}>
          clear
        </button>
      </div>
      <svg ref={svg} viewBox="0 0 640 365" className="art nails" role="group" aria-label="The roots, and the loops around the nails">
        <path className="guide" d="M20 135H285M315 135H625" />
        {[loop(0, 0), loop(1, 0)].map((_, i) => (
          <path key={i} className="cord" d={line(Array.from({ length: 61 }, (_, j) => V(loop(i, j / 60))))} />
        ))}
        {ways.map((way, i) => (
          <path key={i} className="way" d={line(way.slice(0, step + 1).map(Z))} />
        ))}
        {START.map((s, i) => (
          <g key={i}>
            <circle className="seat" cx={Z(s)[0]} cy={Z(s)[1]} r="13" />
            <text x={Z(s)[0] + (i === 2 ? -22 : i === 0 ? 16 : -4)} y={Z(s)[1] + (i === 2 ? -18 : 34)} textAnchor="middle">
              {PLACES[i]}
            </text>
          </g>
        ))}
        {[0, 1, 2].map((i) => {
          const [x, y] = Z(ways[before[i]][step]);
          if (i === 0) return <circle key={i} className="r0" cx={x} cy={y} r="7" />;
          if (i === 1) return <rect key={i} className="r1" x={x - 6.5} y={y - 6.5} width="13" height="13" />;
          return <path key={i} className="r2" d={`M${x} ${y - 9}l8.5 14.5h-17Z`} />;
        })}
        {[2, -2].map((n) => (
          <g key={n}>
            <circle className="nail" cx={V([n, 0])[0]} cy={135} r="6" />
            <text x={V([n, 0])[0]} y={164} textAnchor="middle">
              {dec(n, 0)}
            </text>
          </g>
        ))}
        <circle className="w" cx={V(w)[0]} cy={V(w)[1]} r="7" />
        <path className="guide" d={`M${L} ${Y}H${L + W}`} />
        {word.map((l, i) => (
          <text key={i} x={L + (W * (i + 0.5)) / word.length} y={Y - 22} textAnchor="middle">
            {LETTERS[l]}
          </text>
        ))}
        {word.length > 0 && <Grip svg={svg} x={L + (W * now) / last} y={Y} now={now} min={0} max={last} says={`in loop ${k + 1} of ${word.length}`} kind="b" label="The way of w" move={(x) => move(((x - L) * last) / W)} nudge={(d) => move(now + d)} />}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.6em" } as React.CSSProperties}>
        <p className="big">At the end {moved ? START.map((_, i) => i).filter((i) => end[i] !== i).map((i) => `${PLACES[i]} has gone to ${PLACES[end[i]]}`).join(", ") : "every root is back"}</p>
        <p>
          Turns around 2: {dec(p, 0)}, around −2: {dec(q, 0)}. {moved || p || q ? "So this loop is caught." : word.length ? "Both witnesses are silent." : "Nothing has moved yet."}
        </p>
      </div>
    </>
  );
}
