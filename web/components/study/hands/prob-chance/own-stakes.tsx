"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { Fr, Say } from "../prob-shared/parts";
import { ahead, best, ends } from "./stakes";
import "./chance.css";

const GIVEN = [
  { name: "double", s: [1, 2, 4, 8, 16, 32] },
  { name: "always one", s: [1, 1, 1, 1, 1, 1] },
  { name: "bolder and bolder", s: [1, 3, 6, 12, 24, 48] },
  { name: "only at the end", s: [0, 0, 0, 0, 0, 10] },
];
const PLACE = ["first", "second", "third", "fourth", "fifth", "sixth"];

/** The reader chooses six stakes. The average total is always zero, and only its shape changes. */
export default function OwnStakes() {
  const [s, put] = useState(GIVEN[1].s);
  const out = ends(s);
  const q = ahead(out) * 64;
  const wide = Math.max(1, out.reduce((a, o) => a + (o.total > 0 ? o.weight * o.total : 0), 0));
  let from = 0;
  const { loss, reached } = best(out);
  const [n, d] = q === 0 ? [0, 1] : [q / (q & -q), 64 / (q & -q)];
  return (
    <>
      <p>You bet on heads and go home as soon as heads comes, even if your stake was 0, or after six tosses. Choose the six stakes.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.s.join() === s.join())} on={(i) => put(GIVEN[i].s)} label="Stakes to begin with" />
      <div className="duo">
        <div className="pc-bets" role="table" aria-label="For each outcome its chance, your total, and what it adds to the average">
          <div role="row" className="pc-quiet">
            <span role="columnheader">heads at</span>
            <span role="columnheader">stake</span>
            <span role="columnheader">chance</span>
            <span role="columnheader">total</span>
            <span role="columnheader">chance times total</span>
          </div>
          {out.map((o, i) => {
            const part = o.weight * o.total;
            const left = part >= 0 ? from : from + part;
            from += part;
            return (
              <div role="row" key={i}>
                <span role="cell">{i < 6 ? i + 1 : "never"}</span>
                <span role="cell">{i < 6 ? <Scrub value={s[i]} min={0} max={99} px={7} label={`The ${PLACE[i]} stake`} on={(v) => put(s.map((w, j) => (j === i ? v : w)))} /> : ""}</span>
                <span role="cell"><Fr n={1} d={1 / o.weight} /></span>
                <span role="cell">{signed(o.total)}</span>
                <span role="cell" className="pc-part">
                  <i className={part >= 0 ? "" : "pc-minus"} style={{ left: `${(50 + (50 * left) / wide / 1.02).toFixed(2)}%`, width: `${((50 * Math.abs(part)) / wide / 1.02).toFixed(2)}%` }} />
                </span>
              </div>
            );
          })}
        </div>
        <Say tall={11} narrow={17}>
          <p className="big">You go home ahead with the chance <Fr n={n} d={d} />. The average is 0.</p>
          {loss === 0 ? (
            <p>You bet nothing, so nothing happens.</p>
          ) : (
            <p>
              In the worst case you lose {loss} {loss === 1 ? "coin" : "coins"}. With such a loss no plan with whole coins wins more often than <Fr n={loss} d={loss + 1} /> of the time. {reached ? "Yours does it. With whole coins nobody can do better." : "Can you come closer?"}
            </p>
          )}
          <p>Each bar begins where the one above it ends. Whatever you stake, the last one ends in the middle, where the first began.</p>
        </Say>
      </div>
    </>
  );
}
