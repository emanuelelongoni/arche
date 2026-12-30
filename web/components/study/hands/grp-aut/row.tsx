"use client";

import { type ReactNode, useState } from "react";
import { Choose, Scrub } from "../kit";
import { type Group, symmetries } from "./autos";
import "./aut.css";

/** Choose a group and one of its symmetries. What is shown under it is the caller's. */
export function Pick({ groups, first = 1, children }: { groups: Group[]; first?: number; children: (g: Group, f: number[], many: number) => ReactNode }) {
  const [i, go] = useState(0);
  const [k, set] = useState(first);
  const g = groups[i];
  const all = symmetries(g);
  const at = Math.min(k, all.length);
  return (
    <>
      <Choose names={groups.map((x) => x.name)} at={i} on={(n) => (go(n), set(first))} label="Group" />
      <p>
        Symmetry number <Scrub value={at} min={1} max={all.length} px={all.length > 60 ? 3 : 9} label="Number of the symmetry" on={set} /> of {all.length}
      </p>
      {children(g, all[at - 1], all.length)}
    </>
  );
}

/** The elements, and under each its image. */
export function Images({ g, f, on }: { g: Group; f: number[]; on: (x: number) => boolean }) {
  return (
    <div className="images" role="list">
      {g.names.map((n, x) => (
        <span key={x} role="listitem" data-on={on(x) || undefined}>
          {n}
          <small>↓</small>
          {g.names[f[x]]}
        </span>
      ))}
    </div>
  );
}
