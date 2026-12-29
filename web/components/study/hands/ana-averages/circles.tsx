"use client";

import { useState } from "react";
import { Act, Said, round } from "../ana-shared/plot";
import { choose, discs } from "./mass";

/** Overlapping discs. One takes the largest and throws away what meets it, again and again. */
export default function Circles() {
  const [seed, setSeed] = useState(3);
  const [k, setK] = useState(0);
  const all = discs(seed);
  const { by, taken } = choose(all, k);
  const left = by.filter((b) => b < 0).length;
  const next = choose(all, k + 1).taken[k];
  return (
    <>
      <div className="duo">
        <svg viewBox="0 0 470 470" className="art art--square" role="img" aria-label={`${all.length} discs. ${taken.length} are chosen, ${left} are left.`}>
          {taken.map((t) => (
            <circle key={t} className="rl-wash" cx={round(all[t].x)} cy={round(all[t].y)} r={round(3 * all[t].r)} />
          ))}
          {all.map((d, i) => (taken.includes(i) ? null : <circle key={i} className={by[i] < 0 ? "rl-a" : "rl-dash"} fill="none" cx={round(d.x)} cy={round(d.y)} r={round(d.r)} />))}
          {taken.map((t) => (
            <circle key={t} className="rl-b" fill="none" cx={round(all[t].x)} cy={round(all[t].y)} r={round(all[t].r)} />
          ))}
        </svg>
        <Said tall="12em">
          <p className="big">{left ? `${left} of ${all.length} discs are left.` : `${taken.length} discs are chosen, and they are disjoint.`}</p>
          <p>{!k ? "Take the largest one, and throw away all that meet it." : left ? "Thrown away: the dashed ones. Each of them meets a chosen disc that is not smaller." : `Made three times as large, they cover all ${all.length}. So the region that all of them cover has at most 9 times the area of the chosen ones.`}</p>
          <p className="hands__acts">
            <Act on={() => setK(k + 1)} off={next === undefined}>
              Take the largest
            </Act>
            <Act
              on={() => {
                setSeed(seed + 1);
                setK(0);
              }}
            >
              Other discs
            </Act>
          </p>
        </Said>
      </div>
      <p className="lab">The chosen discs are orange. The shaded ones around them have the same centres and three times the radius.</p>
    </>
  );
}
