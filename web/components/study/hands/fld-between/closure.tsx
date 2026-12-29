"use client";

import { useState } from "react";
import { Choose, Frac, Scrub } from "../kit";
import { SUBSTITUTIONS, apply, order, q, type Q } from "./between";
import "./between.css";

const Show = ({ v }: { v: Q }) => (v[1] === 0 ? <>∞</> : v[1] === 1 ? <>{v[0] < 0 ? "−" : ""}{Math.abs(v[0])}</> : <>{v[0] < 0 ? "−" : ""}<Frac n={Math.abs(v[0])} d={v[1]} /></>);

/** The reader repeats a substitution, and sees what comes back from the fixed functions. */
export default function Closure() {
  const [i, setI] = useState(0);
  const [start, setStart] = useState(3);
  const { name, m, fixed } = SUBSTITUTIONS[i];
  const n = order(m);
  const list: Q[] = [q(start, 1)];
  for (let k = 1; k <= (n || 6); k++) list.push(apply(m, list[k - 1]));
  return (
    <>
      <Choose names={SUBSTITUTIONS.map((s) => <i key={s.name}>{s.name}</i>)} at={i} on={setI} label="The substitution for x" />
      <p>
        Begin with <Scrub value={start} min={2} max={9} label="The number to begin with" on={setStart} /> and repeat.
      </p>
      <p className="btw__list" aria-live="polite">
        {list.map((v, k) => <span key={k}><Show v={v} /></span>)}
        {n === 0 && <span>…</span>}
      </p>
      <div aria-live="polite">
        <p className="big">{n ? `The group has ${n} elements, and it comes back unchanged.` : "The group is infinite, and all substitutions come back."}</p>
        <p>
          {n
            ? <>It fixes the rational functions of {fixed}. The field ℚ(<i>x</i>) has the degree {n} over them. No other substitution fixes them all.</>
            : <>A function that does not change under {name} takes one value at infinitely many numbers, so it is constant. So only the constants are fixed, and every substitution fixes the constants.</>}
        </p>
      </div>
    </>
  );
}
