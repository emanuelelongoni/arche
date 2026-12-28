"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { upTo } from "../grp-permutations/perm";
import { total } from "./count";
import "./tally.css";

const START = { m: 4, n: 6, t: ["1101010", "0110100", "0000000", "1011110", "0000000", "0000000"].map((r) => [...r].map(Number)) };
const mean = (a: number, b: number) => (a % b ? `${a}\u00a0/\u00a0${b}` : `${a / b}`);

/** An evening in which the reader decides who dances with whom. */
export default function Marks() {
  const [{ m, n, t }, set] = useState(START);
  const flip = (i: number, j: number) => set({ m, n, t: t.map((r, a) => (a === i ? r.map((x, b) => (b === j ? 1 - x : x)) : r)) });
  const rows = upTo(m).map((i) => total(t[i].slice(0, n)));
  const cols = upTo(n).map((j) => total(upTo(m).map((i) => t[i][j])));
  const all = total(rows);
  return (
    <>
      <p>
        <Scrub value={m} min={1} max={6} px={26} label="How many leaders" on={(v) => set({ m: v, n, t })} /> {m === 1 ? "leader" : "leaders"} in rows, <Scrub value={n} min={1} max={7} px={26} label="How many followers" on={(v) => set({ m, n: v, t })} /> {n === 1 ? "follower" : "followers"} in columns. Press a place: these two have danced, or not.
      </p>
      <div className="duo">
        <div className="marks" style={{ "--n": n + 1 } as React.CSSProperties} role="group" aria-label="The table of the evening">
          {upTo(m).flatMap((i) => [
            ...upTo(n).map((j) => (
              <button key={`${i} ${j}`} type="button" aria-pressed={!!t[i][j]} aria-label={`Leader ${i + 1} and follower ${j + 1}`} onClick={() => flip(i, j)}>
                {t[i][j] ? <span className="dot" /> : null}
              </button>
            )),
            <span key={`r${i}`} className="marks__sum">{rows[i]}</span>,
          ])}
          {cols.map((c, j) => <span key={j} className="marks__sum">{c}</span>)}
          <span className="marks__all">{all}</span>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">
            On average {mean(all, m)} and {mean(all, n)}.
          </p>
          <p>
            The rows add up to {all}, the columns too. Divided by {m} this is the average of the leaders, divided by {n} that of the followers.
          </p>
          <p>{all ? (m === n ? "There are equally many of both, so the averages are equal, whoever dances with whom." : `The first average divided by the second is ${mean(n, m)}, and no press changes it. Only another number of guests does.`) : "Nobody dances. Then both averages are 0, and one cannot divide them."}</p>
        </div>
      </div>
    </>
  );
}
