"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { cycles, newList, type Names } from "./motions";
import "./portrait.css";

/** Points on a circle with name tags. Two tags that are touched change places. Beside it the list of motions under the new names. */
export function Naming({ from, star }: { from: [string, Names][]; star?: boolean }) {
  const [names, set] = useState<Names>(from[0][1]);
  const [held, hold] = useState<number | null>(null);
  const n = names.length;
  const list = newList(names);
  const kept = list.filter((g) => g.kept).length;
  const all = kept === 2 * n;
  const at = (i: number, r: number) => [150 + r * Math.sin((2 * Math.PI * i) / n + (n === 4 ? -Math.PI / 4 : 0)), 150 - r * Math.cos((2 * Math.PI * i) / n + (n === 4 ? -Math.PI / 4 : 0))].map((v) => Math.round(v * 100) / 100);
  const pick = (i: number) => {
    if (held === null) return hold(i);
    if (held !== i) set(names.map((v, j) => (j === held ? names[i] : j === i ? names[held] : v)));
    hold(null);
  };
  // Lines join the points whose names follow one another.
  const place = names.map((_, k) => names.indexOf(k));
  const step = Math.min((place[1] - place[0] + n) % n, (place[0] - place[1] + n) % n);
  return (
    <>
      <Choose names={from.map((f) => f[0])} at={from.findIndex((f) => f[1].join() === names.join())} on={(i) => (set(from[i][1]), hold(null))} label="Name tags" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square portrait" role="group" aria-label="Places with name tags; touch two of them to exchange the tags">
          {star ? <path d={`M${place.map((p) => at(p, 108).join(" ")).join("L")}Z`} className="side" /> : <path d={`M${names.map((_, i) => at(i, 108).join(" ")).join("L")}Z`} className="side" />}
          {names.map((name, i) => {
            const [x, y] = at(i, 108);
            return (
              <g key={i} className="tag" role="button" tabIndex={0} aria-pressed={held === i} aria-label={`Place ${i + 1}, name ${name}`} onClick={() => pick(i)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), pick(i))}>
                <circle cx={x} cy={y} r={22} className={held === i ? "corner corner--held" : "corner"} />
                <text x={x} y={y + 7}>
                  {name}
                </text>
              </g>
            );
          })}
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
            <p>
              {all ? <b>The same list.</b> : <b>Another list.</b>} {all ? `All ${2 * n} motions` : `Only ${kept} of the ${2 * n} motions`} were on the old list.
            </p>
            {star && all && <p>{step === 1 ? "Names that follow one another are still neighbours on the circle." : `Names that follow one another are now ${step} places apart, and the lines form a star. The list does not notice.`}</p>}
          </div>
          <ul className="motions">
            {list.map((g) => (
              <li key={cycles(g.was)} data-kept={g.kept || undefined}>
                {cycles(g.is)}
              </li>
            ))}
          </ul>
          <p>Touch two tags to exchange them.</p>
        </div>
      </div>
    </>
  );
}
