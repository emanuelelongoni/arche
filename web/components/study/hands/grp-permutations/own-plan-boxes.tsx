"use client";

import "./open-game.css";
import { useState } from "react";
import { Choose } from "../kit";
import { ARRANGEMENTS, GIVEN, changed, losers, others, short, turns, type Plan } from "./open-game";

const WORDS = ["", "one", "two", "three"];
const missed = (l: number[]) => (l.length === 1 ? `${l[0]} fails` : l.length === 2 ? `${l[0]} and ${l[1]} fail` : "all fail");
const miss = (l: number[]) => (l.length === 1 ? `person ${l[0]} misses the own slip` : l.length === 2 ? `the persons ${l[0]} and ${l[1]} miss their slips` : "all three miss their slips");

/** Six arrangements, and in each the slips as they become visible, cut into turns. */
function Table({ plan }: { plan: Plan }) {
  return (
    <table className="og-table">
      <thead>
        <tr>
          <th scope="col">Slips in the boxes 1, 2, 3</th>
          <th scope="col">Boxes stay open</th>
          <th scope="col">Boxes closed again</th>
        </tr>
      </thead>
      <tbody>
        {ARRANGEMENTS.map((s) => {
          const rows = turns(plan, s);
          const lost = losers(plan, s);
          return (
            <tr key={s.join("")}>
              <td>
                {s.map((q, i) => (
                  <span key={i} className="og-box">
                    {q}
                  </span>
                ))}
              </td>
              <td className={short(rows) ? "og-good" : "og-bad"}>
                {rows.map((t, i) => (
                  <span key={i} className="og-turn">
                    {t.join(" ")}
                  </span>
                ))}
              </td>
              <td className={lost.length ? "og-bad" : "og-good"}>{lost.length ? missed(lost) : "all find it"}</td>
            </tr>
          );
        })}
      </tbody>
    </table>
  );
}

function Verdict({ plan }: { plan: Plan }) {
  const won = ARRANGEMENTS.filter((s) => !losers(plan, s).length).length;
  const spared = ARRANGEMENTS.find((s) => losers(plan, s).length > 0 && short(turns(plan, s)));
  return (
    <>
      <p className="big">
        With open boxes your plan wins four times out of six. With closed ones, {won === 4 ? "four times too" : won ? `${WORDS[won]} ${won === 1 ? "time" : "times"}` : "never"}.
      </p>
      {spared ? (
        <p>
          The arrangement {spared.join(", ")} makes a difference: every turn is short, but if the boxes are closed again, {miss(losers(plan, spared))}.
        </p>
      ) : (
        <p>So no plan is better than this one. Only six of the 1728 plans of this form are as good.</p>
      )}
    </>
  );
}

/** A plan for three people, put together by the reader, in the game with open and with closed boxes. */
export default function OwnPlanBoxes() {
  const [plan, put] = useState<Plan>(GIVEN[0].plan);
  return (
    <>
      <p>Three people, three boxes, two openings each. Put a plan together: whoever finds another’s slip goes on to the box that you name.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => JSON.stringify(g.plan) === JSON.stringify(plan))} on={(i) => put(GIVEN[i].plan)} label="A plan to begin with" />
      <div className="duo og">
        <div>
          {plan.map((x, i) => {
            const p = i + 1;
            const [free, rest] = [[1, 2, 3], others(x.first)];
            return (
              <div key={p} className="og-person">
                <div className="og-line">
                  <span>Person {p} opens box</span>
                  <Choose names={free} at={x.first - 1} on={(k) => put(changed(plan, p, null, free[k]))} label={`First box of person ${p}`} />
                </div>
                {others(p).map((q) => (
                  <div key={q} className="og-line og-line--then">
                    <span>finds {q}: then box</span>
                    <Choose names={rest} at={rest.indexOf(x.then[q])} on={(k) => put(changed(plan, p, q, rest[k]))} label={`Second box of person ${p} after the slip ${q}`} />
                  </div>
                ))}
              </div>
            );
          })}
        </div>
        <div>
          <Table plan={plan} />
          <div className="duo__say og-say" aria-live="polite">
            <Verdict plan={plan} />
          </div>
        </div>
      </div>
    </>
  );
}
