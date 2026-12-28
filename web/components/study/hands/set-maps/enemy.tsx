"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { PLANS, lastRight, said } from "./sets";
import { listed } from "./words";
import "./enemy.css";

/** The reader is the enemy, knows the plan, and sets the hats of eleven people. */
export default function Enemy() {
  const [{ plan, hats }, set] = useState({ plan: 0, hats: [0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0] });
  const { says } = PLANS[plan];
  const words = said(says, hats);
  const right = hats.flatMap((h, n) => (h === words[n] ? [n] : []));
  const last = lastRight(says, hats);
  const turn = (n: number) => set({ plan, hats: hats.map((h, i) => (i === n ? 1 - h : h)) });
  return (
    <>
      <p>You are the enemy. All hats from number 11 on are white, and you know the plan:</p>
      <Choose names={PLANS.map((p) => p.name)} at={plan} on={(i) => set({ plan: i, hats })} label="The plan" />
      <div className="hats">
        {hats.map((h, n) => (
          <button key={n} type="button" aria-label={`Person ${n}: ${h ? "black" : "white"} hat, says ${words[n] ? "black" : "white"}`} data-right={h === words[n] || undefined} onClick={() => turn(n)}>
            {n}
            <i data-black={h || undefined} />
            <u data-black={words[n] || undefined} />
          </button>
        ))}
        <span className="rest">…</span>
      </div>
      <div aria-live="polite" style={{ minHeight: "8.5em" }}>
        <p className="lab">Under each number the hat, and below it the colour that this person says. Shaded: who is right. Press a hat to change it.</p>
        <p className="big">{right.length ? `${11 - right.length} of eleven are wrong.` : "All eleven are wrong."}</p>
        <p>
          {right.length
            ? `Still right: ${listed(right)}. Can you make all of them wrong?`
            : "The plan was good for nothing here, and any other would do no better. You only have to begin at the right end."}
        </p>
      </div>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" disabled={last < 0} onClick={() => turn(last)}>
          {last < 0 ? "Nobody is right any more" : `Give person ${last} the other hat`}
        </button>
        <span className="lab">{last < 0 ? "" : last < 10 ? `Those from ${last + 1} on do not see it, and say what they said.` : "Nobody with a larger number sees it."}</span>
      </p>
    </>
  );
}
