"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { upTo } from "./maps";
import { clash, value, type Rule } from "./sets";
import "./told.css";

const RULES: { name: React.ReactNode; rule: Rule; of: (x: React.ReactNode) => React.ReactNode }[] = [
  { name: <>x<sup>2</sup></>, rule: "square", of: (x) => <>{x}<sup>2</sup></> },
  { name: <>2<sup>x</sup></>, rule: "power", of: (x) => <>2<sup>{x}</sup></> },
  { name: "x itself", rule: "x", of: (x) => x },
];

/** Somebody is told the remainder of x on division by m, and shall find that of a rule on division by n. */
export default function Told() {
  const [{ r, m, n }, set] = useState({ r: 0, m: 6, n: 4 });
  const put = (change: object) => set({ r, m, n, ...change });
  const { rule, of } = RULES[r];
  const bad = clash(rule, m, n);
  return (
    <>
      <Choose names={RULES.map((x) => x.name)} at={r} on={(i) => put({ r: i })} label="The rule" />
      <p>
        You think of a whole number x ≥ 0, and tell me only its remainder on division by <Scrub value={m} min={1} max={12} label="You tell the remainder on division by" on={(v) => put({ m: v })} />. I want to know the remainder of {of(<i>x</i>)} on division by <Scrub value={n} min={1} max={12} label="I want the remainder on division by" on={(v) => put({ n: v })} />.
      </p>
      <div className="duo">
        <div className="leaves" style={{ "--n": m } as React.CSSProperties}>
          {upTo(m).map((c) => (
            <div key={c} data-clash={(bad && bad[0] % m === c) || undefined}>
              <b>{c}</b>
              {upTo(4).map((k) => (
                <span key={k} data-now={bad?.includes(c + k * m) || undefined}>
                  <small>{c + k * m}</small> {value(rule, c + k * m, n)}
                </span>
              ))}
            </div>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="lab">Each column is a class: what you tell, and below it small the numbers x, large the remainder that I want.</p>
          {bad ? (
            <>
              <p className="big">I cannot know it.</p>
              <p>
                For {bad[0]} and for {bad[1]} you tell me the same. But {of(bad[0])} leaves {value(rule, bad[0], n)}, and {of(bad[1])} leaves {value(rule, bad[1], n)}. The rule is not a rule for these classes.
              </p>
            </>
          ) : (
            <>
              <p className="big">I always know it.</p>
              <p>
                {n === 1 ? (
                  "On division by 1 the remainder is always 0, and I need not be told anything."
                ) : rule === "x" ? (
                  `${m} is a multiple of ${n}. So two numbers that differ by a multiple of ${m} also differ by a multiple of ${n}.`
                ) : rule === "square" ? (
                  <>
                    If x grows by {m}, then x<sup>2</sup> grows by {2 * m}x + {m * m}, and this is a multiple of {n} for every x.
                  </>
                ) : (
                  <>
                    2<sup>{m}</sup> leaves the remainder 1. So multiplying by it changes no remainder, and x may grow by {m} as often as you like.
                  </>
                )}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
