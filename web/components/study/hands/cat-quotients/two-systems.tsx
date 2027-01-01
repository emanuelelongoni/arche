"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { upTo } from "../set-numbers/counting";
import { after, clash, type System } from "./systems";
import "./two-systems.css";

const DAYS = ["Mo", "Tu", "We", "Th", "Fr", "Sa", "Su"];
const PAIRS: { name: string; X: System; Y: System }[] = [
  { name: "a week to a day and a night", X: { t: 0, c: 7 }, Y: { t: 0, c: 2 } },
  { name: "twelve hours to four", X: { t: 0, c: 12 }, Y: { t: 0, c: 4 } },
  { name: "the numbers to a week", X: { t: 0, c: 0 }, Y: { t: 0, c: 7 } },
  { name: "a week to the numbers", X: { t: 0, c: 7 }, Y: { t: 0, c: 0 } },
];
const STEPS = 15;
const said = ({ t, c }: System) => (c ? `${t ? `${t} ${t === 1 ? "place" : "places"}, and then ` : ""}a circle of ${c}` : "the numbers 0, 1, 2, …");

/** Two systems, and the one candidate for an arrow between them. */
export default function TwoSystems() {
  const [{ X, Y }, set] = useState({ X: PAIRS[0].X, Y: PAIRS[0].Y });
  const bad = clash(X, Y);
  const name = (S: System, k: number) => (S.c === 7 && !S.t ? DAYS[after(S, k)] : String(after(S, k)));
  const dials = (S: System, on: (s: System) => void, which: string) => (
    <>
      <Scrub value={S.t} min={0} max={5} px={20} label={`${which}: places before the circle`} on={(t) => on({ t, c: S.c || 1 })} /> {S.t === 1 ? "place" : "places"}, and then {S.c ? "a circle of " : "no circle, "}
      <Scrub value={S.c} min={0} max={12} px={20} label={`${which}: places on the circle`} show={(v) => v || "on for ever"} on={(c) => on({ t: c ? S.t : 0, c })} />
    </>
  );
  return (
    <>
      <p>
        X has {dials(X, (s) => set({ X: s, Y }), "X")}. Y has {dials(Y, (s) => set({ X, Y: s }), "Y")}. Both start at the first place, and the rule goes to the next one.
      </p>
      <Choose names={PAIRS.map((p) => p.name)} at={PAIRS.findIndex((p) => JSON.stringify([p.X, p.Y]) === JSON.stringify([X, Y]))} on={(i) => set({ X: PAIRS[i].X, Y: PAIRS[i].Y })} label="Two systems" />
      <div className="walks" tabIndex={0} role="img" aria-label={`X is ${said(X)}. Y is ${said(Y)}.`}>
        {(["steps", "X", "Y"] as const).map((row) => (
          <div key={row}>
            <b>{row}</b>
            {upTo(STEPS).map((k) => (
              <span key={k} data-bad={(row !== "steps" && bad?.includes(k)) || undefined} data-again={(row === "X" && X.c > 0 && k >= X.t + X.c) || undefined}>
                {row === "steps" ? k : name(row === "X" ? X : Y, k)}
              </span>
            ))}
            <span>…</span>
          </div>
        ))}
      </div>
      <div className="duo__say" style={{ "--say": "9.5em" } as React.CSSProperties} aria-live="polite">
        <p className="big">{bad ? "No arrow from X to Y." : "Exactly one arrow from X to Y."}</p>
        <p>
          {bad
            ? `The start must go to the start, and a step to a step. So what stands in the row of X must go to what stands below it. But ${name(X, bad[0])} stands there after ${bad[0]} steps and again after ${bad[1]}, and below it stand ${name(Y, bad[0])} and ${name(Y, bad[1])}.`
            : X.c
              ? "Each place of X goes to what stands below it. Where a place of X comes again, the same place of Y comes again. No other arrow is possible, since every step was forced."
              : "In the numbers nothing ever comes again, so nothing can go wrong. Whatever Y you take, there is one arrow, and only one."}
        </p>
      </div>
    </>
  );
}
