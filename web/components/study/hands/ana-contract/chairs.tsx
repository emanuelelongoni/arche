"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { apart, move, stay, type Hall } from "./hall";
import "./contract.css";

const GIVEN: { name: string; hall: Hall }[] = [
  { name: "0, 1, 3, 7", hall: { chairs: [0, 1, 3, 7], to: [0, 0, 1, 2] } },
  { name: "0, 4, 6, 7", hall: { chairs: [0, 4, 6, 7], to: [1, 2, 3, 3] } },
  { name: "0, 1, 2, 3", hall: { chairs: [0, 1, 2, 3], to: [1, 1, 2, 2] } },
];
const [L, S, TOP, ROW] = [120, 720, 50, 52];
const X = (c: number, last: number) => L + (c / last) * S;

/** The reader sends the people to other chairs. Does the rule hold, and who has not moved? */
export default function Chairs() {
  const [hall, setHall] = useState(GIVEN[0].hall);
  const svg = useRef<SVGSVGElement>(null);
  const { chairs, to } = hall;
  const last = chairs.at(-1)!;
  const bad = apart(hall);
  const quiet = stay(hall);
  const send = (i: number, k: number) => setHall({ chairs, to: to.map((t, j) => (j === i ? Math.min(chairs.length - 1, Math.max(0, k)) : t)) });
  const nearest = (px: number) => chairs.reduce((b, c, k) => (Math.abs(X(c, last) - px) < Math.abs(X(chairs[b], last) - px) ? k : b), 0);
  return (
    <>
      <p>Send each person to a chair. Afterwards any two of them shall be closer together than before.</p>
      <Choose names={GIVEN.map((g) => `chairs at ${g.name}`)} at={GIVEN.findIndex((g) => g.hall.chairs.join() === chairs.join())} on={(i) => setHall(GIVEN[i].hall)} label="The hall" />
      <svg ref={svg} viewBox={`0 0 960 ${TOP + ROW * chairs.length + 10}`} className="art" role="group" aria-label="One row for each person, one column for each chair">
        {chairs.map((c) => (
          <g key={c}>
            <path className="guide" d={`M${X(c, last)} ${TOP - 14}V${TOP + ROW * chairs.length}`} />
            <text x={X(c, last)} y={26}>
              {c}
            </text>
          </g>
        ))}
        {chairs.map((c, i) => {
          const y = TOP + 22 + i * ROW;
          return (
            <g key={i}>
              <path className="hop hop-a" d={`M${X(c, last)} ${y}H${X(chairs[to[i]], last)}`} />
              <circle className={bad?.includes(i) ? "seat seat-bad" : "seat"} cx={X(c, last)} cy={y} r={14} />
              <Grip svg={svg} x={X(chairs[to[i]], last)} y={y} now={chairs[to[i]]} min={chairs[0]} max={last} kind={to[i] === i ? "b" : "a"} label={`The person at ${c} goes to`} move={(px) => send(i, nearest(px))} nudge={(d) => send(i, to[i] + d)} />
            </g>
          );
        })}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.6em" } as React.CSSProperties}>
        {bad ? (
          <>
            <p className="big">The rule is broken.</p>
            <p>
              The people at {chairs[bad[0]]} and {chairs[bad[1]]} were at the distance {chairs[bad[1]] - chairs[bad[0]]}, and now they are at the distance {Math.abs(chairs[to[bad[0]]] - chairs[to[bad[1]]])}. {quiet.length === 0 ? "Nobody has stayed where they were, but this is no wonder now." : quiet.length === 1 ? `Only the person at ${chairs[quiet[0]]} has not moved.` : `${quiet.length} people have not moved.`}
            </p>
          </>
        ) : (
          <>
            <p className="big">The rule holds, and the person at {chairs[quiet[0]]} has not moved.</p>
            <p>
              The others have moved by at least {Math.min(...chairs.flatMap((_, i) => (i === quiet[0] ? [] : [move(hall, i)])))}. {last === chairs.length - 1 ? "Here neighbours are at the distance 1, so they must share a chair, and all go to one." : "Can you find a way in which somebody else stays?"}
            </p>
          </>
        )}
      </div>
    </>
  );
}
