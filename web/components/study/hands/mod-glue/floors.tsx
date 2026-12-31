"use client";

import { useState } from "react";
import { Choose, Frac, Scrub } from "../kit";
import { common, groupName, mod } from "./glue";
import "./glue.css";

const SIZES = [4, 6, 8];

/** Two extensions of ℤ/m by ℤ as steps over the same m places. In the sum the heights are added. */
export default function Floors() {
  const [i, choose] = useState(1);
  const [v, put] = useState([1, 1]);
  const [k, setK] = useState(2);
  const m = SIZES[i];
  const low = (a: number, j: number) => mod(a * j, m) / m;
  const rules = [v[0], v[1], v[0] + v[1]];
  const set = (j: number, n: number) => put(v.map((w, l) => (l === j ? n : w)));
  const pick = (j: number) => {
    choose(j);
    put(v.map((w) => Math.min(w, SIZES[j] - 1)));
    setK(Math.min(k, SIZES[j] - 1));
  };
  return (
    <>
      <Choose names={SIZES.map((s) => `ℤ/${s} on top`)} at={i} on={pick} label="The group on top" />
      <div className="mg-three">
        {rules.map((a, j) => (
          <div key={j}>
            <p>{m}{"xyz"[j]} = {j < 2 ? <Scrub value={v[j]} min={0} max={m - 1} label={`The right side of the ${["first", "second"][j]} rule`} on={(n) => set(j, n)} /> : a}</p>
            <svg viewBox="0 0 120 172" className="mg" role="img" aria-label={`Steps for the rule with ${a}`}>
              <rect x={10 + (100 / m) * k} y={2} width={100 / m} height={168} className="w" rx={3} />
              {[0, 1, 2].map((f) => <path key={f} d={`M6 ${160 - 72 * f}H114`} className="g" />)}
              {Array.from({ length: m }, (_, q) => [0, 1].map((f) => <circle key={`${q} ${f}`} cx={10 + (100 / m) * (q + 0.5)} cy={160 - 72 * (low(a, q) + f)} r={4.6} className={f === 0 && low(a, q) === 0 ? "a" : "r"} />))}
            </svg>
          </div>
        ))}
      </div>
      <div aria-live="polite">
        <p>
          Over <i>k</i> = <Scrub value={k} min={0} max={m - 1} label="The place k" on={setK} />: the heights <Frac n={mod(v[0] * k, m)} d={m} /> and <Frac n={mod(v[1] * k, m)} d={m} /> have the sum <Frac n={mod(v[0] * k, m) + mod(v[1] * k, m)} d={m} />.
        </p>
        <p>The groups in the middle: {groupName(common(v[0], m))} and {groupName(common(v[1], m))}. The group in the middle of the sum of the two extensions:</p>
        <p className="big">{groupName(common(rules[2], m))}</p>
      </div>
      <p>A full dot stands at the height 0. The elements of finite order are exactly those at the height 0, because {m} times an element is {m} times its height.</p>
    </>
  );
}
