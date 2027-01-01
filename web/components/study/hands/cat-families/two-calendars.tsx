"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { CALENDARS, type Day } from "./calendars";
import "./two-calendars.css";

const ASK = ["Which year?", "Which month?", "Which day?", "What is your first entry?", "Is it a pair?"];
const range: [number, number][] = [
  [1900, 2100],
  [1, 12],
  [1, 31],
];
const NAMES = ["The year x", "The month y", "The day z"];

/** One day in two calendars. The reader asks both, and sees which questions belong to the day and which to the way it is stored. */
export default function TwoCalendars() {
  const [{ day, mine, yours, ask }, set] = useState<{ day: Day; mine: number; yours: number; ask: number }>({ day: [1987, 6, 13], mine: 0, yours: 1, ask: 3 });
  const put = (change: object) => set({ day, mine, yours, ask, ...change });
  const answer = (c: number) => (ask < 3 ? `${day[ask]}` : ask === 3 ? CALENDARS[c].first(day) ?? "I have none, I am one number" : CALENDARS[c].first(day) === null ? "no" : "yes");
  const same = answer(mine) === answer(yours);
  return (
    <>
      <p>
        The day with {day.map((v, i) => (
          <span key={i}>
            {["x = ", ", y = ", ", z = "][i]}
            <Scrub value={v} min={range[i][0]} max={range[i][1]} label={NAMES[i]} on={(n) => put({ day: day.map((w, j) => (j === i ? n : w)) })} />
          </span>
        ))}
        . Ask both calendars:
      </p>
      <Choose names={ASK} at={ask} on={(i) => put({ ask: i })} label="A question" />
      <div className="duo duo--even calendars">
        {[mine, yours].map((c, who) => (
          <div key={who}>
            <p className="lab">{who ? "Your calendar stores" : "My calendar stores"}</p>
            <Choose names={CALENDARS.map((k) => k.name)} at={c} on={(i) => put(who ? { yours: i } : { mine: i })} label={who ? "Your calendar" : "My calendar"} />
            <p className="big">{CALENDARS[c].shows(day)}</p>
            <p>“{answer(c)}.”</p>
          </div>
        ))}
      </div>
      <div className="duo__say" style={{ "--say": "7em" } as React.CSSProperties} aria-live="polite">
        <p>
          {ask < 3
            ? "The same answer, for every day and for each of the four ways to store it. This question is one of the three projections, and the translation respects it. Whatever can be said with the three alone is said about the day."
            : mine === yours
              ? "The same answer, but only because the two calendars store the day in the same way. Change one of them."
              : same
                ? ask === 4
                  ? "The same answer, by luck: both are made of brackets. Take the calendar with one number."
                  : "The same answer, by luck. Change the day a little."
                : "Different answers. So the question was not about the day, but about the way it is stored, and the translation does not respect it."}
        </p>
        {(mine === 3 || yours === 3) && <p className="lab">The one number counts all triples, 31 days for each month, also the 30th of February.</p>}
      </div>
    </>
  );
}
