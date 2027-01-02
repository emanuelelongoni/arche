"use client";

import { useState } from "react";
import { Choose } from "../kit";
import "../alg-shared/small.css";

const HANGS = ["a finger on a corner", "a thread from corner to corner", "a pin in the middle"];
const TURNS = ["quarter", "half turn", "three quarters"];

/** The reader joins turns of a sheet to one proof that its place is equal to itself, and carries something along it. */
export default function TurnedSheet() {
  const [path, go] = useState([1, 2]);
  const [h, hang] = useState(0);
  const q = path.reduce((a, b) => a + b, 0) % 4;
  const moved = h === 0 ? q !== 0 : h === 1 ? q % 2 === 1 : false;
  const C = [[95, 95], [205, 95], [205, 205], [95, 205]];
  const shape = (k: number, ghost: boolean) => {
    const s = { stroke: ghost ? "var(--ink-4)" : "var(--other)", fill: "none", strokeWidth: 3, strokeDasharray: ghost ? "3 5" : undefined };
    if (h === 0) return <circle cx={C[k][0]} cy={C[k][1]} r={13} style={ghost ? s : { fill: "var(--other)" }} />;
    if (h === 1) return <path d={`M${C[k][0]} ${C[k][1]}L${C[(k + 2) % 4][0]} ${C[(k + 2) % 4][1]}`} style={s} />;
    return <circle cx={150} cy={150} r={8} style={{ fill: "var(--other)" }} />;
  };
  return (
    <>
      <p>Join turns, one after the other. Each time the sheet comes back to its place, so together they are one proof that the place is equal to itself.</p>
      <Choose names={HANGS} at={h} on={hang} label="What is carried along" />
      <div className="keyrow" role="group" aria-label="Turns">
        {TURNS.map((t, i) => (
          <button key={t} type="button" disabled={path.length > 7} onClick={() => go([...path, i + 1])}>
            {t}
          </button>
        ))}
        <button type="button" disabled={!path.length} onClick={() => go(path.slice(0, -1))}>
          take back
        </button>
      </div>
      <div className="duo duo--even">
        <svg viewBox="0 0 300 300" className="art art--square" role="img" aria-label={`The sheet, turned by ${q} quarters in all`} style={{ maxWidth: 340, margin: "0 auto" }}>
          <rect x={95} y={95} width={110} height={110} fill="var(--air-2)" stroke="var(--canopy)" strokeWidth={1.6} />
          {moved && shape(0, true)}
          {shape(q, false)}
          {q > 0 && <path className="goal" d={["", "M95 62A110 110 0 0 1 205 62", "M95 62A110 110 0 0 1 238 205", "M95 62A110 110 0 1 1 95 238"][q]} />}
          {q > 0 && <path className="goal" d={["", "M193 47L205 62L186 63", "M245 187L238 205L225 191", "M114 239L95 238L107 224"][q]} />}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">{q === 0 ? "This proof is refl." : `This proof is the turn by ${["", "one quarter", "two quarters", "three quarters"][q]}.`}</p>
          <p>{path.length ? `Joined: ${path.join(" + ")} ${path.length > 1 ? "quarters" : path[0] === 1 ? "quarter" : "quarters"}${path.reduce((a, b) => a + b, 0) > 3 ? ", and a full turn counts as none" : ""}.` : "Nothing has been done."}</p>
          <p>
            {moved
              ? `${["The finger is on another corner", "The thread lies on the other diagonal"][h]}. So this proof is not refl.`
              : q === 0
                ? "Whatever is carried along it comes back to where it was."
                : h === 1
                  ? "The thread lies as before, though its ends are exchanged. As long as one looks only at where it lies, it does not tell this proof from refl."
                  : "The pin does not move, whichever turn it is. It tells none of the four proofs from another."}
          </p>
        </div>
      </div>
    </>
  );
}
