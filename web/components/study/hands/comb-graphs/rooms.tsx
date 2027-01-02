"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { list } from "../grp-permutations/draw";
import { circle, ring } from "./graph";
import { Net } from "./net";

const WHO = ["Anna", "Bruno", "Clara", "David", "Eva"];

/** Five committees, and an hour for each. */
export default function Rooms() {
  const [q, allow] = useState(2);
  const [hour, set] = useState([1, 2, 1, 1, 2]);
  const g = ring(5);
  const bad = g.l.map(([a, b]) => hour[a] === hour[b]);
  const twice = WHO.filter((_, i) => bad[i]);
  const mid = circle(5, 200, 153, 74);
  return (
    <>
      <Choose names={["two hours", "three hours"]} at={q - 2} on={(i) => { allow(i + 2); set(hour.map((h) => Math.min(h, i + 2))); }} label="How many hours" />
      <div className="duo">
        <Net g={g} at={circle(5, 200, 155, 118)} W={400} H={290} r={24} press={(x) => set(hour.map((h, i) => (i === x ? (h % q) + 1 : h)))} names={(x) => hour[x]} look={(x) => `net__c${hour[x]}`} line={(i) => (bad[i] ? "pway--other" : "")} label={`The hours of the five committees: ${hour.join(", ")}`}>
          {WHO.map((w, i) => {
            // The middle between the places i and i + 1.
            const [a, b] = [mid[i], mid[(i + 1) % 5]];
            return (
              <text key={w} x={Math.round((a[0] + b[0]) / 2)} y={Math.round((a[1] + b[1]) / 2) + 5} className="small">
                {w}
              </text>
            );
          })}
        </Net>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{twice.length ? `${list(twice)} would have to be in two rooms at once.` : "Nobody is in two rooms at once."}</p>
          <p>Each circle is a committee with its hour, and on each line stands the person who sits in both. Press a committee to give it another hour.</p>
        </div>
      </div>
    </>
  );
}
