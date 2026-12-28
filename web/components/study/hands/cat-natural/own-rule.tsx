"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { answers, caught, type Sly } from "./sly";
import "./own-rule.css";

const RULES: { name: string; r: Sly }[] = [
  { name: "sly", r: { never: 3, even: 1, odd: 3 } },
  { name: "slyer", r: { never: 1, even: 1, odd: 7 } },
  { name: "honest", r: { never: 2, even: 2, odd: 2 } },
  { name: "backwards", r: { never: -1, even: -1, odd: -1 } },
];
const power = (n: number) => (n === 0 ? "e" : n === 1 ? "x" : <>x<sup>{signed(n)}</sup></>);

/** The reader's own rule, which may look at the order of x. The page looks for a homomorphism that refutes it. */
export default function OwnRule() {
  const [r, set] = useState(RULES[0].r);
  const c = caught(r);
  const dial = (what: keyof Sly, label: string) => <Scrub value={r[what]} min={-6} max={12} label={label} show={power} on={(v) => set({ ...r, [what]: v })} />;
  return (
    <>
      <p>
        Make a rule that looks before it answers. If x never comes back to e, answer {dial("never", "The answer for infinite order")}. If x has an even order, answer {dial("even", "The answer for an even order")}. If x has an odd order, answer {dial("odd", "The answer for an odd order")}.
      </p>
      <Choose names={RULES.map((o) => o.name)} at={RULES.findIndex((o) => JSON.stringify(o.r) === JSON.stringify(r))} on={(i) => set(RULES[i].r)} label="A rule" />
      <div className="answers">
        {answers(r).map(({ n, all }) => (
          <table key={n}>
            <caption>ℤ/{n}</caption>
            <tbody>
              {all.map((y, x) => (
                <tr key={x} data-bad={(c?.j === n && x === 1) || undefined}>
                  <td>{x}</td>
                  <td>↦ {y}</td>
                </tr>
              ))}
            </tbody>
          </table>
        ))}
      </div>
      <div className="duo__say" style={{ "--say": "11em" } as React.CSSProperties} aria-live="polite">
        <p className="big">{c ? "Caught." : r.never === r.even && r.even === r.odd ? <>You are back at {power(r.never)} for everyone.</> : "Not caught yet."}</p>
        {c ? (
          <p>
            Take the homomorphism from {c.k ? `ℤ/${c.k}` : "ℤ"} to ℤ/{c.j} that sends 1 to 1. In {c.k ? `ℤ/${c.k}` : "ℤ"} your rule answers with {signed(c.k ? r[c.k % 2 ? "odd" : "even"] : r.never)}
            {c.k ? " times 1" : ""}. This is carried to {c.should} in ℤ/{c.j}. But there your rule answers with {c.says}.
          </p>
        ) : (
          <p>This rule agrees with every homomorphism, and it does not matter that it looked at the order of x.</p>
        )}
        <p>{c ? "Change one of the three answers. Each repair will force another, until all three are the same." : "Nothing was gained by looking. The answer for 1 in ℤ has decided all the others."}</p>
      </div>
    </>
  );
}
