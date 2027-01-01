"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and } from "../lin-shared/parts";
import { hours } from "./hours";

const GIVEN = [
  { n: 12, a: 4, b: 8 },
  { n: 12, a: 4, b: 6 },
  { n: 12, a: 5, b: 8 },
  { n: 12, a: 0, b: 0 },
];

/** An equation a·x = b on a clock of the reader's own: the hours with a·x = 0, and the solutions as a turned copy of them. */
export default function Clock() {
  const [{ n, a, b }, set] = useState(GIVEN[0]);
  const [zero, all] = [hours(n, a, 0), hours(n, a, b)];
  // Rounded, so that the page and the server write the same numbers.
  const at = (x: number, r: number) => [240 + Math.sin((x * 2 * Math.PI) / n) * r, 200 - Math.cos((x * 2 * Math.PI) / n) * r].map((v) => Math.round(v * 10) / 10);
  const some = (h: number[]) => (h.length > 6 ? <>{h.slice(0, 5).join(", ")}, … up to {h.at(-1)}</> : and(h));
  const put = (o: Partial<typeof GIVEN[0]>) => {
    const next = { n, a, b, ...o };
    set({ n: next.n, a: Math.min(next.a, next.n - 1), b: Math.min(next.b, next.n - 1) });
  };
  return (
    <>
      <p>
        On a clock with <Scrub value={n} min={2} max={24} label="Hours on the clock" on={(v) => put({ n: v })} /> hours, solve <Scrub value={a} min={0} max={n - 1} label="The factor" on={(v) => put({ a: v })} /> · <i>x</i> = <Scrub value={b} min={0} max={n - 1} label="The right side" on={(v) => put({ b: v })} />.
      </p>
      <Choose names={["4x = 8", "4x = 6", "5x = 8", "0x = 0"]} at={GIVEN.findIndex((g) => g.n === n && g.a === a && g.b === b)} on={(i) => set(GIVEN[i])} label="An equation to begin with" />
      <div className="duo">
        <svg viewBox="0 0 480 400" className="art art--square" role="img" aria-label={`Solutions: ${all.join(", ") || "none"}`} style={{ maxWidth: 420, margin: "0 auto" }}>
          <circle cx={240} cy={200} r={138} className="axis" />
          {Array.from({ length: n }, (_, x) => {
            const [[X, Y], [tx, ty]] = [at(x, 138), at(x, 176)];
            const [k, s] = [zero.includes(x), all.includes(x)];
            return (
              <g key={x}>
                {k && <circle cx={X} cy={Y} r={18} className="goal" style={{ fill: "var(--field)" }} />}
                <circle cx={X} cy={Y} r={s ? 11 : 4} className={s ? "dot-a" : "num--goal"} style={s ? undefined : { fill: "var(--ink-4)" }} />
                <text x={tx} y={ty + 6}>
                  {x}
                </text>
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">{all.length ? <>{all.length === 1 ? "One solution" : `${all.length} solutions`}: {some(all)}.</> : "No solution."}</p>
          <p>
            {zero.length === 1 ? `Only 0 is sent to 0 (with a ring). ` : <>The hours {some(zero)} are sent to 0 (with a ring). </>}
            {!all.length
              ? `These hours would tell how many solutions there are, if there were any. But ${a} · x never comes to ${b}.`
              : b === 0
                ? "The right side is 0, so these are the solutions."
                : <>Take the solution {all[0]} and add each of these hours, and you have all solutions. Turn the rings by {all[0]} {all[0] === 1 ? "hour" : "hours"}, and they lie on the dark points.</>}
          </p>
          {zero.length === 1 && <p>So for no right side are there two solutions, and as there are {n} hours and {n} right sides, each right side has one.</p>}
        </div>
      </div>
    </>
  );
}
