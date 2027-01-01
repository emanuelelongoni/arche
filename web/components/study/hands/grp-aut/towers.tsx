"use client";

import { useState } from "react";
import { Choose } from "../kit";
import "./aut.css";

/** Number of elements, and of conjugations from inside. Zero where this was not calculated. */
export const TOWERS: { name: string; steps: [number, number][] }[] = [
  { name: "Pentagon", steps: [[10, 10], [20, 20], [20, 20], [20, 20]] },
  { name: "A₅", steps: [[60, 60], [120, 120], [120, 120], [120, 120]] },
  { name: "Square", steps: [[8, 4], [8, 4], [8, 4], [8, 4]] },
  { name: "C₇", steps: [[7, 1], [6, 1], [2, 1], [1, 1]] },
  { name: "Octagon", steps: [[16, 8], [32, 16], [64, 0], [2048, 0]] },
];

/** A group, the group of its symmetries, and so on, with the map from each to the next. */
export default function Towers() {
  const [i, go] = useState(0);
  const [k, set] = useState(0);
  const { steps } = TOWERS[i];
  const [n, inner] = steps[k];
  const next = steps[k + 1]?.[0] ?? (inner === n ? n : 0);
  return (
    <>
      <Choose names={TOWERS.map((t) => t.name)} at={i} on={(j) => (go(j), set(0))} label="Begin with" />
      <div className="tower">
        {steps.map(([m, c], j) => (
          <span key={j}>
            {j > 0 && <i>{steps[j - 1][1] === steps[j - 1][0] && m === steps[j - 1][0] ? "=" : "→"}</i>}
            <button type="button" aria-pressed={j === k} aria-label={`Group number ${j + 1}, ${m} elements`} onClick={() => set(j)} data-done={(c === m && (steps[j + 1]?.[0] ?? m) === m) || undefined}>
              {m}
            </button>
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        {inner ? (
          <p>
            This group has {n} element{n > 1 ? "s" : ""}. They give {inner} different conjugation{inner > 1 ? "s" : ""}.
            {inner === n ? " So the map from g to conjugation by g is injective." : " So different elements give the same conjugation."}
          </p>
        ) : (
          <p>This group has {n} elements. The number was found with a computer. How many conjugations it has is not shown here.</p>
        )}
        {next > 0 && inner > 0 && (
          <p>
            It has {next} symmetr{next > 1 ? "ies" : "y"}. {inner === next ? (inner === n ? "All come from inside. The group is complete." : "All come from inside, but the group is not complete.") : inner === n ? "Not all come from inside. The group is not complete." : "The group is not complete."}
          </p>
        )}
      </div>
    </>
  );
}
