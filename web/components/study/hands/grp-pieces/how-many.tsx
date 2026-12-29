"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { pieces, type Kind } from "./numbers";
import "./pieces.css";

const KINDS: [string, Kind, string][] = [
  ["Cyclic", "cyclic", "elements in the cyclic group"],
  ["Polygon", "polygon", "corners of the polygon"],
  ["All permutations", "all", "things that are permuted"],
  ["Even permutations", "even", "things that are permuted"],
];

/** A family of groups, its size and its pieces. */
export default function HowMany() {
  const [k, go] = useState(0);
  const [n, set] = useState(60);
  const [, kind, what] = KINDS[k];
  const { size, list } = pieces(kind, n);
  const digits = size.toString();
  const told = digits.length < 16 ? digits.replace(/\B(?=(\d{3})+$)/g, " ") : `a number with ${digits.length} digits`;
  return (
    <>
      <Choose names={KINDS.map((x) => x[0])} at={k} on={(i) => (go(i), KINDS[i][1] === "polygon" && set(Math.max(n, 3)))} label="Family" />
      <p>
        <Scrub value={n} min={kind === "polygon" ? 3 : 1} max={128} px={5} label={`Number of ${what}`} on={set} /> {what}
      </p>
      <div aria-live="polite">
        <p className="blocks">
          {list.length === 0 && <span>No piece at all.</span>}
          {list.map((p, i) => (
            <span key={i} className="block" data-large={p[0] === "A" || undefined}>
              {p[0] === "A" ? <>A<sub>{p.slice(1)}</sub></> : p}
            </span>
          ))}
        </p>
        <p className="duo__say" style={{ "--say": "3.2em" } as React.CSSProperties}>
          {size === 1n ? "One element" : `Elements: ${told}`}. {list.length === 1 ? "One piece: the group is simple." : `${list.length} pieces.`}
        </p>
      </div>
    </>
  );
}
