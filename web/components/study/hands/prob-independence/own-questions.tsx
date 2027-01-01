"use client";

import { useState } from "react";
import { Say } from "../prob-shared/parts";
import { rows, yes } from "./questions";
import "../prob-chance/chance.css";
import "./independence.css";

const SETS = [1, 2, 4, 3, 5, 6, 7];
const coins = (s: number) => [1, 2, 3].filter((c) => s & (1 << (c - 1)));
const name = (s: number) => coins(s).join(" ");
const toss = (t: number) => coins(7).map((c) => (t & (1 << (c - 1)) ? "H" : "T")).join("");
const list = (w: string[]) => (w.length < 2 ? w.join("") : `${w.slice(0, -1).join(", ")} and ${w[w.length - 1]}`);

/** Three coins and the seven questions about the parity of heads. Which choices are independent, all together? */
export default function OwnQuestions() {
  const [asked, ask] = useState([1, 2, 3]);
  const r = rows(asked, 3);
  const free = r.seen === r.all;
  return (
    <>
      <p>I ask whether the number of heads is odd among the coins</p>
      <div className="pc-trust" role="group" aria-label="Sets of coins">
        {SETS.map((s) => (
          <button key={s} type="button" aria-pressed={asked.includes(s)} aria-label={`coins ${name(s)}`} onClick={() => ask(SETS.filter((x) => (x === s ? !asked.includes(s) : asked.includes(x))))}>
            {name(s)}
          </button>
        ))}
      </div>
      <div className="duo">
        <div className="pi-answers" role="table" aria-label="The eight results and the answers" style={{ gridTemplateColumns: `4.4em repeat(${Math.max(1, asked.length)}, 34px)` }}>
          <span className="pi-head">result</span>
          {asked.length ? asked.map((s) => <span key={s} className="pi-head">{name(s)}</span>) : <span />}
          {[7, 3, 5, 6, 1, 2, 4, 0].map((t) => [
            <span key={`t${t}`}>{toss(t)}</span>,
            ...(asked.length ? asked.map((s) => <span key={`${t}${s}`} className={yes(s, t) ? "pi-yes" : ""}>{yes(s, t) ? "yes" : "no"}</span>) : [<span key={`n${t}`} />]),
          ])}
        </div>
        <Say tall={12} narrow={18}>
          {asked.length < 2 ? (
            <p className="big">Ask at least two questions.</p>
          ) : (
            <>
              <p className="big">{free ? "Independent, all together." : "Independent in pairs, but not all together."}</p>
              <p>{r.seen === r.all ? `All ${r.all} rows of answers come, each equally often.` : `Of ${r.all} rows of answers only ${r.seen} come.`}</p>
              <p>{r.missing ? `For the sets in this order, ${list(r.missing.map((m) => (m ? "yes" : "no")))} never comes.` : asked.length === 3 ? "A fourth question will not find room. Try it." : "Any two different questions are independent, whichever you take."}</p>
            </>
          )}
        </Say>
      </div>
    </>
  );
}
