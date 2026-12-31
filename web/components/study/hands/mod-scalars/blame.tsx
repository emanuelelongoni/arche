"use client";

import { useState, type CSSProperties } from "react";
import { Choose, Scrub } from "../kit";
import { gcd } from "../numbers";
import { lost } from "./hours";
import { Hours, and, around, count } from "./parts";

const GIVEN = [
  [6, 8],
  [5, 8],
  [4, 4],
  [2, 12],
  [12, 5],
];
const [LEFT, RIGHT, MID, R] = [150, 450, 156, 96];

/** The hours that a multiplication loses on one clock, and their culprits on the other. */
export default function Blame() {
  const [[m, n], set] = useState([6, 8]);
  const [j, setJ] = useState(1);
  const all = lost(m, n);
  const d = gcd(m, n);
  const at = Math.min(j, d - 1);
  const { x, k } = all[at];
  const put = (a: number, b: number) => {
    set([a, b]);
    setJ(1);
  };
  const kind = (which: "x" | "k") => (h: number) => (h === all[at][which] && h ? "found" : all.some((p) => p[which] === h) ? (h ? "dot-a" : "hour-c") : "");
  const [p, q] = [around(x, n, R), around(k, m, R)];
  return (
    <>
      <p>
        Multiply by <Scrub value={m} min={1} max={12} px={24} label="The factor m" on={(v) => put(v, n)} /> on the clock with <Scrub value={n} min={1} max={12} px={24} label="The hours n" on={(v) => put(m, v)} /> {n === 1 ? "hour" : "hours"}.
      </p>
      <div className="hands__acts">
        <Choose names={GIVEN.map(([a, b]) => `${a} on ${b}`)} at={GIVEN.findIndex(([a, b]) => a === m && b === n)} on={(i) => put(GIVEN[i][0], GIVEN[i][1])} label="Numbers to begin with" />
        <Choose names={["exchange the two numbers"]} at={-1} on={() => set([n, m])} label="Exchange" />
      </div>
      <div className="duo">
        <svg viewBox="0 0 600 316" className="art" role="group" aria-label={`Lost hours ${and(all.map((o) => o.x))}, culprits ${and(all.map((o) => o.k))}`}>
          {d > 1 && at > 0 && <path d={`M${LEFT + p[0]} ${MID + p[1]}L${RIGHT + q[0]} ${MID + q[1]}`} className="goal" />}
          <g transform={`translate(${LEFT} ${MID})`}>
            <Hours n={n} r={R} kind={kind("x")} />
            <text y={6}>{count(n, "hour")}</text>
          </g>
          <g transform={`translate(${RIGHT} ${MID})`}>
            <Hours n={m} r={R} kind={kind("k")} />
            <text y={6}>{count(m, "hour")}</text>
          </g>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
          {d === 1 ? (
            <>
              <p className="big">Only 0 becomes 0. Nothing goes missing.</p>
              <p>
                {m} and {n} have no common factor larger than 1, and so {n} kills no hour except 0 on the clock with {count(m, "hour")}. Nobody there can do any harm.
              </p>
            </>
          ) : (
            <>
              <p className="big">
                {d === 2 ? `Besides 0, the hour ${all[1].x} becomes 0.` : `Besides 0, the hours ${and(all.slice(1).map((o) => o.x))} become 0.`}
              </p>
              <p>
                {d > 2 ? (
                  <>
                    Take the <Scrub value={at} min={1} max={d - 1} px={24} label="Which lost hour" show={(v) => `${v}${v === 1 ? "st" : v === 2 ? "nd" : v === 3 ? "rd" : "th"}`} on={setJ} /> of them.{" "}
                  </>
                ) : null}
                The culprit of {x} is the hour {k} on the clock with {count(m, "hour")}, for {m} · {x} = {n} · {k} = {m * x}.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
