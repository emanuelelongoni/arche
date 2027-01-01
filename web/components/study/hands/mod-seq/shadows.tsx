"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { and, gcd, mod, upTo } from "../ring-quotient/integers";
import "../ring-quotient/cells.css";

const GIVEN = [
  { n: 12, a: 8 },
  { n: 15, a: 6 },
  { n: 9, a: 2 },
  { n: 10, a: 0 },
];

/** Multiplication by a on a clock: what is lost, what arrives, and the classes that say what does not arrive. */
export default function Shadows() {
  const [{ n, a }, set] = useState(GIVEN[1]);
  const [class_, look] = useState(1);
  const d = gcd(a, n);
  const c = Math.min(class_, d - 1);
  const lost = upTo(n).filter((x) => mod(a * x, n) === 0);
  return (
    <>
      <p>
        On a clock with <Scrub value={n} min={1} max={20} label="How many hours" on={(v) => set({ n: v, a })} /> hours multiply by <Scrub value={a} min={0} max={20} label="By which number" on={(v) => set({ n, a: v })} />. The large number is the hour, the small one its image.
      </p>
      <Choose names={GIVEN.map((g) => `${g.n} hours, by ${g.a}`)} at={GIVEN.findIndex((g) => g.n === n && g.a === a)} on={(i) => set(GIVEN[i])} label="A map to begin with" />
      <div className="places" style={{ "--n": 10, "--few": 5 } as React.CSSProperties}>
        {upTo(n).map((x) => (
          <button key={x} type="button" data-on={x % d === 0 ? "full" : x % d === c ? "part" : undefined} aria-label={`Look at the class of ${x}`} onClick={() => look(x % d)}>
            <span>
              {x}
              <small>↦ {mod(a * x, n)}</small>
            </span>
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
        <p>
          Lost: {lost.length === n ? "every hour goes" : lost.length > 1 ? `${and(lost)} go` : "only 0 goes"} to 0. The kernel has {d} {d === 1 ? "element" : "elements"}.
        </p>
        <p>
          The dark hours arrive. {d === 1 ? "These are all hours, so there is only one class modulo them, and the cokernel has 1 element." : `Modulo them there are ${d} classes. So the cokernel has ${d} elements.`}
        </p>
        <p className="big">{d === 1 ? "Nothing is lost, and everything arrives." : `As much is missing at the end as is lost: ${d}.`}</p>
        {d > 1 && <p>{c ? `Light: the class of ${c}.` : "You look at the class of 0."} Press an hour to see its class.</p>}
      </div>
    </>
  );
}
