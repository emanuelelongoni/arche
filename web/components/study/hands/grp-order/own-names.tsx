"use client";

import { useState } from "react";
import { upTo } from "../grp-foundations/groups";
import "../grp-homs/own-match.css";
import "./own-names.css";

const THINGS = ["sun", "moon", "star"];
/** Numbers as names for three things: the product that they carry over. */
export default function OwnNames() {
  const [{ names, held, before }, put] = useState({ names: [0, 1, 2], held: -1, before: "" });
  const times = (n: number[]) => upTo(3).map((x) => upTo(3).map((y) => n.indexOf((n[x] + n[y]) % 3)));
  const table = times(names);
  const touch = (i: number) => {
    if (held < 0) return put({ names, held: i, before });
    const next = [...names];
    [next[held], next[i]] = [names[i], names[held]];
    put({ names: next, held: -1, before: held === i ? before : String(times(next)) === String(table) ? "same" : "other" });
  };
  const e = names.indexOf(0);
  const [p, q] = [names.indexOf(1), names.indexOf(2)];
  return (
    <>
      <p>Each thing has a number for its name. Touch two things to exchange their names.</p>
      <div className="match" role="group" aria-label="The names">
        {THINGS.map((t, i) => (
          <button key={t} type="button" aria-pressed={i === held} aria-label={`${t} has the name ${names[i]}`} onClick={() => touch(i)}>
            <span>{t}</span>
            <b>{names[i]}</b>
          </button>
        ))}
      </div>
      <div className="duo duo--even">
        <div className="nametable" role="img" aria-label={upTo(3).flatMap((x) => upTo(3).map((y) => `${THINGS[x]} times ${THINGS[y]} is ${THINGS[table[x][y]]}`)).join(", ")}>
          <span>·</span>
          {THINGS.map((t) => (
            <b key={t}>{t}</b>
          ))}
          {THINGS.map((t, x) => [
            <b key={t}>{t}</b>,
            ...upTo(3).map((y) => (
              <div key={`${x},${y}`} data-e={table[x][y] === e || undefined}>
                {THINGS[table[x][y]]}
              </div>
            )),
          ])}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
          <p className="big">The {THINGS[e]} is the identity.</p>
          <p>
            So {THINGS[p]} times {THINGS[p]} is {THINGS[q]}, for 1 + 1 = 2. And {THINGS[p]} times {THINGS[q]} is {THINGS[e]}.
          </p>
          <p>
            {before === "same"
              ? "You have exchanged two names, and the table has not changed at all. Different names can give the same product."
              : before === "other"
                ? "The table has changed. It is another product on the same set, and a group again."
                : "No law has to be checked: each one holds for the numbers."}
          </p>
        </div>
      </div>
    </>
  );
}
