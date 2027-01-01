"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { mod } from "../lin-shared/exact";
import { common } from "./tables";
import { Tensor, say } from "./said";
import "./own-cyclic.css";

const GIVEN = [
  { name: "2 and 3", m: 2, n: 3 },
  { name: "4 and 6", m: 4, n: 6 },
  { name: "5 and 5", m: 5, n: 5 },
  { name: "1 and 7", m: 1, n: 7 },
];
const own = kept({ m: 4, n: 6 });

/** ℤ/m ⊗ ℤ/n for the reader's own m and n: the table of all products a ⊗ b. */
export default function OwnCyclic() {
  const { m, n } = own.use();
  const { d, u, v } = common(m, n);
  return (
    <>
      <p>
        ℤ/<Scrub value={m} min={1} max={10} px={18} label="The first number m" on={(m) => own.set({ m })} /> <Tensor /> ℤ/<Scrub value={n} min={1} max={10} px={18} label="The second number n" on={(n) => own.set({ n })} />. Or take
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.m === m && g.n === n)} on={(i) => own.set({ m: GIVEN[i].m, n: GIVEN[i].n })} label="Two numbers to begin with" />
      <div className="duo">
        <div className="crosstab" style={{ "--n": n } as React.CSSProperties} role="img" aria-label={`A table with ${m} rows and ${n} columns, in which ${d} different element${d > 1 ? "s occur" : " occurs"}`}>
          {Array.from({ length: m * n }, (_, i) => {
            const c = mod(Math.floor(i / n) * (i % n), d);
            return (
              <span key={i} style={{ "--part": `${d > 1 ? Math.round((c / (d - 1)) * 62) : 0}%` } as React.CSSProperties}>
                {c}
              </span>
            );
          })}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p>{say("In row *a* and column *b*, counted from 0, stands the number *k* with *a* ⊗ *b* = *k* (1 ⊗ 1).")}</p>
          <p className="big">{d === 1 ? "Nothing is left. The group is 0." : `A group with ${d} elements.`}</p>
          <p>
            {say(`Both ${m} and ${n} kill 1 ⊗ 1. So ${signed(u)} · ${m} ${v < 0 ? "−" : "+"} ${Math.abs(v)} · ${n} = ${d} kills it too.`)}{" "}
            {d === 1 ? "And 1 kills only what is 0." : `Less than ${d} does not: the numbers in the table are products modulo ${d}, and this is a map that is additive in each argument.`}
          </p>
        </div>
      </div>
    </>
  );
}
