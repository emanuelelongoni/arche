"use client";

import { DM_Serif_Display } from "next/font/google";
import { useState } from "react";
import { line, tight, TRICK, without, type Cord, type Turn } from "../../lib/days/nails";
import { Stage, type PostProps } from "./Stage";

const display = DM_Serif_Display({ weight: "400", subsets: ["latin"], variable: "--day-display", preload: false });
const XS = [300, 520];
const Y = 190;
const HOOKS: [number, number][] = [[310, 420], [510, 420]];
const PLAIN: Cord = [[0, 1], [1, 1]];
const SIDES = ["left", "right"];
const TURNS: [Turn, string, string][] = [
  [[0, 1], "Left nail, clockwise", "left ↻"],
  [[0, -1], "Left nail, anticlockwise", "left ↺"],
  [[1, 1], "Right nail, clockwise", "right ↻"],
  [[1, -1], "Right nail, anticlockwise", "right ↺"],
];
const MOST = 8;

export default function Nails({ post }: PostProps) {
  const [kind, setKind] = useState<"trick" | "plain" | "own">("trick");
  const [own, setOwn] = useState<Cord>([]);
  const [out, setOut] = useState<number[]>([]);
  const cord = kind === "trick" ? TRICK : kind === "plain" ? PLAIN : own;
  const held = tight(out.reduce(without, cord));
  const hangs = held.length > 0;
  const solved = kind === "own" && out.length === 0 && hangs && [0, 1].every((n) => tight(without(own, n)).length === 0);
  const pull = (nail: number) => setOut(out.includes(nail) ? out.filter((n) => n !== nail) : [...out, nail]);
  const told = solved
    ? "This cord does it: it needs both nails."
    : kind === "own" && own.length === 0
      ? "Lead the cord round the nails, one turn after the other."
      : out.length === 0
        ? hangs
          ? ""
          : "This cord holds nothing. It undoes itself."
        : hangs
          ? `The ${SIDES[1 - out[0]]} nail holds it alone.`
          : out.length === 2
            ? "Without nails nothing hangs."
            : tight(cord).length
              ? `The ${SIDES[out[0]]} nail is out, and the other one doesn’t hold it.`
              : "This cord holds nothing. It undoes itself.";
  return (
    <Stage
      post={post}
      className={display.variable}
      art={
        <svg className="hanging" viewBox="60 0 700 760" role="img" aria-label={`A picture on a cord with ${held.length} turns round ${2 - out.length} nails. ${hangs ? "It hangs." : "It lies on the floor."}`}>
          <path className="hanging__floor" d="M-2000 718H3000V1200H-2000Z" />
          <path className="hanging__rail" d="M-2000 700H3000V718H-2000Z" />
          <g className={hangs ? "hanging__picture" : "hanging__picture is-down"}>
            {hangs ? (
              <>
                <path className="hanging__edge" d={line(held, XS, Y, HOOKS)} />
                <path className="hanging__cord" d={line(held, XS, Y, HOOKS)} />
              </>
            ) : (
              <path className="hanging__cord" d="M310 420C300 330 350 372 400 384S520 340 510 420" />
            )}
            <rect x="262" y="414" width="296" height="228" fill="#b98a35" />
            <rect x="272" y="424" width="276" height="208" fill="#e3bd68" />
            <rect x="288" y="440" width="244" height="176" fill="#f6efe0" />
            {/* The three rings of the story, in the frame. */}
            <g className="hanging__rings">
              {[[410, 502], [385, 545], [435, 545]].map(([x, y], i) => <circle key={i} cx={x} cy={y} r="42" />)}
            </g>
          </g>
          {XS.map((x, n) => (
            <g key={n} className={out.includes(n) ? "hanging__nail is-out" : "hanging__nail"} onClick={() => pull(n)}>
              <circle cx={x} cy={Y} r="34" fill="transparent" />
              <circle cx={x} cy={Y} r="11" />
              <circle className="hanging__shine" cx={x - 3} cy={Y - 3} r="3.5" />
            </g>
          ))}
        </svg>
      }
    >
      <p className="stage__told" role="status">
        {told}
      </p>
      <div className="stage__acts">
        {[0, 1].map((n) => (
          <button key={n} type="button" aria-pressed={out.includes(n)} onClick={() => pull(n)}>
            {out.includes(n) ? `Put the ${SIDES[n]} nail back` : `Pull the ${SIDES[n]} nail`}
          </button>
        ))}
        <label>
          The cord{" "}
          <select value={kind} onChange={(e) => (setKind(e.target.value as "own"), setOut([]))}>
            <option value="trick">needs both</option>
            <option value="plain">the usual way</option>
            <option value="own">wind it yourself</option>
          </select>
        </label>
      </div>
      {kind === "own" && (
        <div className="stage__acts">
          {TURNS.map(([turn, name, short]) => (
            <button key={name} type="button" aria-label={name} disabled={own.length === MOST} onClick={() => (setOwn([...own, turn]), setOut([]))}>
              {short}
            </button>
          ))}
          <button type="button" disabled={!own.length} onClick={() => (setOwn(own.slice(0, -1)), setOut([]))}>
            One back
          </button>
        </div>
      )}
    </Stage>
  );
}
