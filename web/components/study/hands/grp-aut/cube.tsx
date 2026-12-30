"use client";

import { useState } from "react";
import { face, ROUND_CORNER, ROUND_K, then, type Turn } from "./autos";
import "./aut.css";

const START: Turn = [1, 2, 3];

/** A cube with the names of six quaternions. Turning it is a symmetry of the group. */
export default function Cube() {
  const [t, set] = useState<Turn>(START);
  const [met, meet] = useState(new Set([START.join()]));
  const turn = (by: Turn) => {
    const n = then(by, t);
    set(n);
    meet((m) => new Set(m).add(n.join()));
  };
  // the name that now lies where the face with the number p was at the beginning
  const lies = (p: number) => {
    const i = t.findIndex((a) => Math.abs(a) === p);
    return face(t[i] > 0 ? i + 1 : -(i + 1));
  };
  return (
    <div className="duo">
      <svg viewBox="0 0 300 260" className="art names-cube" role="img" aria-label={`In front on the left ${lies(1)}, on the right ${lies(2)}, on top ${lies(3)}`}>
        <path d="M60 80L150 132V236L60 184Z" />
        <path d="M150 132L240 80V184L150 236Z" />
        <path d="M60 80L150 28L240 80L150 132Z" />
        <text x={105} y={168}>{lies(1)}</text>
        <text x={195} y={168}>{lies(2)}</text>
        <text x={150} y={90}>{lies(3)}</text>
      </svg>
      <div>
        <p className="turns">
          <button type="button" onClick={() => turn(ROUND_K)}>Turn on the table</button>
          <button type="button" onClick={() => turn(ROUND_CORNER)}>Turn about the front corner</button>
          <button type="button" onClick={() => set(START)}>Back</button>
        </p>
        <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
          <p>
            Round the corner stand {lies(1)}, {lies(2)}, {lies(3)}, and indeed {lies(1)} · {lies(2)} = {lies(3)}.
          </p>
          <p>
            The symmetry: i ↦ {face(t[0])}, j ↦ {face(t[1])}, k ↦ {face(t[2])}.
          </p>
          <p>{met.size === 24 ? "You have met all 24 symmetries." : `Met so far: ${met.size} of 24.`}</p>
        </div>
      </div>
    </div>
  );
}
