"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { clash, switched } from "./groups";
import "./presentations.css";

const [FIRST, HOUSES] = [-1, 15];
const X = (i: number) => 38 + (i - FIRST) * 40;
const SWAP = { "12": [1, 0, 2], "23": [0, 2, 1], "": [0, 1, 2] };
const NAMES = ["●", "■", "▲"];

function Street({ y, k, m, hit }: { y: number; k: number; m: number; hit: number[] }) {
  return (
    <>
      {Array.from({ length: HOUSES }, (_, j) => j + FIRST).map((i) => {
        const s = SWAP[switched(i, k, m)];
        const does = switched(i, k, m) !== "";
        return (
          <g key={i}>
            {hit.includes(i) && <rect className="patch patch--b" x={X(i) - 18} y={y - 22} width={36} height={102} />}
            {s.map((to, x) => (
              <path key={x} className={does && to !== x ? `way ${k ? "way--b" : ""}` : "thin"} d={`M${X(i) - 11 + 11 * x} ${y}V${y + 6}L${X(i) - 11 + 11 * to} ${y + 50}V${y + 56}`} />
            ))}
          </g>
        );
      })}
    </>
  );
}

/** The false street: the reader chooses the rule that shall fail, and tests any rule. */
export default function Lamps() {
  const [m, setM] = useState(5);
  const [k, setK] = useState(2);
  const hit = clash(k, m);
  const things = [0, 1, 2];
  const put = (order: ("12" | "23" | "")[]) => order.reduce((now, s) => { const out = [...now]; SWAP[s].forEach((to, x) => (out[to] = now[x])); return out; }, things).map((x) => NAMES[x]).join(" ");
  const [one, two] = [switched(m, 0, m), switched(m, k, m)];
  return (
    <>
      <p>
        In this street <i>a</i> exchanges the things on the places 1 and 2 at the house 0, and those on the places 2 and 3 at the house <Scrub value={m} min={1} max={6} label="The second house at which a works" on={setM} />. Test the rule <i>R</i><sub>k</sub> for <i>k</i> = <Scrub value={k} min={1} max={6} label="The distance k of the rule" on={setK} />.
      </p>
      <svg viewBox="0 0 640 232" className="art rules" role="img" aria-label={`Above, a works at the houses 0 and ${m}. Below, a carried on by ${k} works at the houses ${k} and ${m + k}.`}>
        <Street y={26} k={0} m={m} hit={hit} />
        <Street y={114} k={k} m={m} hit={hit} />
        {Array.from({ length: HOUSES }, (_, j) => j + FIRST).map((i) => (
          <text key={i} x={X(i)} y={210} textAnchor="middle">{i < 0 ? `−${-i}` : i}</text>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p>
          Above is <i>a</i>. Below is the same, moved on by {k}: it works at the houses {k} and {m + k}.
        </p>
        {hit.length ? (
          <>
            <p className="big">The rule R{[..."" + k].map((d) => "₀₁₂₃₄₅₆₇₈₉"[+d]).join("")} is broken.</p>
            <p>
              At the house {m} both do something. The things ● ■ ▲ become {put([one, two])} if the upper one comes first, and {put([two, one])} if the lower one comes first.
            </p>
          </>
        ) : (
          <>
            <p className="big">The rule R{[..."" + k].map((d) => "₀₁₂₃₄₅₆₇₈₉"[+d]).join("")} holds.</p>
            <p>At no house do both do something. So it does not matter which comes first.</p>
          </>
        )}
      </div>
    </>
  );
}
