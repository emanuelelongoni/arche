"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { GROUPS, orbits, six } from "./six.ts";
import "./coverings.css";

const at = ([x, y]: [number, number]) => [170 + 74 * x, 170 - 74 * y].map((c) => Math.round(c * 10) / 10);

/** The six points u over one w, glued by a subgroup, and the row of the table that belongs to it. */
export default function TwoLists() {
  const [i, setI] = useState(1);
  const g = GROUPS[i];
  const parts = orbits(i);
  const points = six();
  return (
    <>
      <p>The six points u over one w. Points that are joined are exchanged by the subgroup, so they are glued.</p>
      <Choose names={GROUPS.map((h) => h.name)} at={i} on={setI} label="The subgroup" />
      <svg viewBox="0 0 640 340" className="art cov" role="img" aria-label={`Six points in ${parts.length} classes, and as many layers`}>
        <circle className="thin" cx="170" cy="170" r={74 * 1.6} />
        <circle className="thin" cx="170" cy="170" r={74 / 1.6} />
        {parts.map((p, k) => (
          <path key={k} className="walk" d={`M${p.map((j) => at(points[j]).join(" ")).join("L")}Z`} />
        ))}
        {points.map((p, k) => (
          <circle key={k} className="mine" cx={at(p)[0]} cy={at(p)[1]} r="8" />
        ))}
        {parts.map((p, k) => (
          <g key={k}>
            <path className="wire" d={`M380 ${70 + 32 * k}H600`} />
            <circle className="mine" cx="490" cy={70 + 32 * k} r="6" />
          </g>
        ))}
        <path className="wire" d="M380 300H600" />
        <circle className="shadow" cx="490" cy="300" r="6" />
        <text x="612" y="305" style={{ textAnchor: "start" }}>
          w
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.6em" } as React.CSSProperties}>
        <p className="big">
          Field ℂ({g.field}), degree {parts.length}. Space: {g.space}, {parts.length} {parts.length === 1 ? "sheet" : "sheets"}.
        </p>
        <p>
          The subgroup has {6 / parts.length} {parts.length === 6 ? "element" : "elements"}, and {6 / parts.length} times {parts.length} is 6. {g.note}
        </p>
      </div>
    </>
  );
}
