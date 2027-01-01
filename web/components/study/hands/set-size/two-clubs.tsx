"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { club, common, steps } from "./clubs";
import "./size.css";

const ROWS = 5;
const x = (n: number) => {
  const r = Math.floor(Math.log2(n));
  return 16 + (608 * (n - 2 ** r + 0.5)) / 2 ** r;
};
const y = (n: number) => 26 + 62 * Math.floor(Math.log2(n));
const all = Array.from({ length: 2 ** ROWS - 1 }, (_, i) => i + 1);

/** Two clubs of numbers as branches of a tree. The reader leads each branch to any number of the last row. */
export default function TwoClubs() {
  const [ends, setEnds] = useState([18, 20]);
  const [who, setWho] = useState(0);
  const clubs = ends.map((n) => club(steps(n)));
  const both = common(clubs[0], clubs[1]);
  const same = ends[0] === ends[1];
  // A press on a number of the chosen branch changes nothing. A press elsewhere leads the branch through that number, and from there on by doubling.
  const lead = (n: number) => {
    let m = n;
    while (m < 2 ** (ROWS - 1)) m = clubs[who].includes(m) ? clubs[who][clubs[who].indexOf(m) + 1] : 2 * m;
    setEnds(ends.map((e, i) => (i === who ? m : e)));
  };
  return (
    <div className="clubs">
      <div className="hands__acts">
        <Choose label="Which club is led" names={["first club", "second club"]} at={who} on={setWho} />
      </div>
      <svg viewBox="0 0 640 318" className="art" role="group" aria-label="A tree of the numbers from 1 to 31. Below each number from 1 to 15 stand its double and its double plus one.">
        {all.slice(1).map((n) => {
          const m = n >> 1;
          const on = clubs.map((c) => c.includes(n));
          return (
            <g key={n}>
              <path className="clubs__edge" d={`M${x(m)} ${y(m)}L${x(n)} ${y(n)}`} />
              {on.map((o, i) => o && <path key={i} className={`clubs__own walkers--${"ab"[i]}`} d={`M${x(m) + (on[0] && on[1] ? 5 * i - 2.5 : 0)} ${y(m)}L${x(n) + (on[0] && on[1] ? 5 * i - 2.5 : 0)} ${y(n)}`} />)}
            </g>
          );
        })}
        {clubs.map((c, i) => (
          <path key={i} className={`clubs__on walkers--${"ab"[i]}`} d={`M${x(c[ROWS - 1]) + (same ? 5 * i - 2.5 : 0)} ${y(c[ROWS - 1])}v40`} />
        ))}
        {all.map((n) => {
          const k = clubs.map((c) => c.includes(n));
          return (
            <g
              key={n}
              className="clubs__node"
              data-on={k[0] && k[1] ? "both" : k[0] ? "a" : k[1] ? "b" : undefined}
              role="button"
              tabIndex={n === 1 ? -1 : 0}
              aria-label={`Lead the ${who ? "second" : "first"} club through ${n}`}
              onClick={() => lead(n)}
              onKeyDown={(e) => {
                if (e.key !== "Enter" && e.key !== " ") return;
                e.preventDefault();
                lead(n);
              }}
            >
              <rect className="clubs__hit" x={x(n) - 19} y={y(n) - 24} width={38} height={48} />
              <circle cx={x(n)} cy={y(n)} r={17} />
              <text x={x(n)} y={y(n) + 7} textAnchor="middle">
                {n}
              </text>
            </g>
          );
        })}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as React.CSSProperties}>
        {clubs.map((c, i) => (
          <p key={i} className={`clubs__list walkers--${"ab"[i]}`}>
            {c.join(", ")}, …
          </p>
        ))}
        <p>{same ? "As far as the tree is drawn, the two clubs agree. If they are different, they part further below." : `They have ${both.length === 1 ? "only the member 1" : `the members ${both.slice(0, -1).join(", ")} and ${both[both.length - 1]}`} in common, and no other, however they go on.`}</p>
      </div>
    </div>
  );
}
