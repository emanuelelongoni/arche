"use client";

import { useState } from "react";
import { Scrub, signed } from "../kit";
import { between, common, groupName } from "./glue";
import "./glue.css";

const term = (n: number, k: number) => `${n ? `${n} − ` : "−"}${k === 1 ? "" : k}x`;

/** The plane of the elements n + kx. The reader sets the rule mx = a and sees which elements lie on the way from 0 to a − mx. */
export default function Rules() {
  const [m, setM] = useState(6);
  const [a, setA] = useState(2);
  const [c, setC] = useState(0);
  const on = between(a, m);
  const g = common(a, m);
  const at = (n: number, k: number) => [34 + 27 * n, 26 + 27 * k];
  const [ex, ey] = at(a, m);
  return (
    <>
      <p className="mg-eq">
        <Scrub value={m} min={1} max={8} label="The factor in the rule" on={setM} /> · <i>x</i> = <Scrub value={a} min={0} max={8} label="The right side of the rule" on={setA} />
      </p>
      <div className="duo">
        <svg viewBox="0 0 290 268" className="mg" style={{ maxWidth: 340 }} role="img" aria-label={`The line from 0 to ${term(a, m)} passes ${on.length} other points`}>
          {Array.from({ length: 81 }, (_, i) => {
            const [x, y] = at(i % 9, Math.floor(i / 9));
            return <circle key={i} cx={x} cy={y} r={2.2} className="n" />;
          })}
          <path d={`M${at(0, 0)}L${ex} ${ey}`} className="l" />
          <circle cx={34} cy={26} r={5.5} className="a" />
          <circle cx={ex} cy={ey} r={5.5} className="a" />
          {on.map(([n, k]) => <circle key={k} cx={at(n, k)[0]} cy={at(n, k)[1]} r={5} className="r" />)}
        </svg>
        <div className="duo__say" aria-live="polite">
          <p>Both full dots are 0.</p>
          <p>{on.length ? `On the way: ${on.map(([n, k]) => term(n, k)).join(", ")}. ${g} times each of them is 0.` : "No other point lies on the way. No element other than 0 becomes 0 if one multiplies it by 1, 2, 3, …"}</p>
          <p className="big">{groupName(g)}</p>
          <p>
            With another name: {m} · (<i>x</i> + <Scrub value={c} min={-3} max={3} label="What is added to x" on={setC} />) = {signed(a + m * c)}. {c ? "The group is the same. Only another element has got the name." : "Nothing is added yet, so this is the rule itself."}
          </p>
        </div>
      </div>
    </>
  );
}
