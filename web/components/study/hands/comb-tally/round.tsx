"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Tap, count, list } from "../grp-permutations/draw";
import { upTo } from "../grp-permutations/perm";
import { circle } from "../comb-graphs/graph";
import { fits } from "./count";
import "./tally.css";

const N = 8;
const START = [3, 5, 1, 6, 2, 7, 4, 0];

/** Eight friends, eight cards, and a table top that turns. */
export default function Round() {
  const [at, set] = useState(START);
  const [p, turn] = useState(0);
  const [held, hold] = useState<number | null>(null);
  const by = fits(at);
  const friends = circle(N, 200, 170, 142);
  const seats = circle(N, 200, 170, 88);
  const on = (place: number) => at.findIndex((a) => (a + p) % N === place);
  const press = (place: number) => {
    const c = on(place);
    if (held === null) return hold(c);
    set(at.map((a, i) => (i === c ? at[held] : i === held ? at[c] : a)));
    hold(null);
  };
  const best = by.map((x) => x.length).indexOf(Math.max(...by.map((x) => x.length)));
  return (
    <>
      <p>
        The table top is turned by <Scrub value={p} min={0} max={N - 1} px={26} label="How many steps the table is turned" on={turn} /> {p === 1 ? "step" : "steps"}. Press two cards to exchange them.
      </p>
      <div className="duo">
        <svg viewBox="0 0 400 340" className="art art--square rings" role="group" aria-label="The round table with its cards, and the friends around it">
          <circle cx={200} cy={170} r={116} className="top__table" />
          {friends.map(([x, y], i) => (
            <text key={i} x={x} y={y + 7} fontWeight={on(i) === i ? 700 : 400}>
              {i + 1}
            </text>
          ))}
          {seats.map(([x, y], i) => {
            const c = on(i);
            return (
              <Tap key={i} x={x} y={y} r={26} label={`In front of friend ${i + 1}: card ${c + 1}`} pressed={held === c} on={() => press(i)}>
                <circle r={19} className={`spot ${held === c ? "spot--other" : c === i ? "spot--on" : ""}`} />
                <text y={7}>{c + 1}</text>
              </Tap>
            );
          })}
        </svg>
        <div>
          <div className="marks" style={{ "--n": N, maxWidth: 300, marginBottom: 14 } as React.CSSProperties} role="img" aria-label={`Right cards after 0 to 7 steps: ${by.map((x) => x.length).join(", ")}`}>
            {upTo(N).map((q) => <span key={q} className={`marks__place ${by[q].length > 1 ? "marks__on" : ""} ${q === p ? "marks__none" : ""}`}>{by[q].length}</span>)}
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
            <p className="big">{by[p].length ? `${by[p].length === 1 ? "One friend has" : `${by[p].length} friends have`} the right card: ${list(by[p].map((x) => x + 1))}.` : "Nobody has the right card."}</p>
            <p>Above: how many are right after 0, 1, …, 7 steps. These numbers always add up to 8.</p>
            <p>
              {by[0].length === 0
                ? `Now nobody is right without turning, so 8 marks lie in 7 columns. ${best === p ? "Here two or more have come together." : "Some column has at least two."}`
                : Math.max(...by.map((x) => x.length)) > 1 ? `Without turning ${count(by[0].length, "friend")} ${by[0].length === 1 ? "is" : "are"} right already.` : "Now every column has exactly one. This can happen only because one friend was right at the beginning."}
            </p>
          </div>
        </div>
      </div>
    </>
  );
}
