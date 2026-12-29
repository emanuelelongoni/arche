"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { closer, off, type Sheet } from "./paper";
import "./line.css";

const Fraction = ({ r }: { r: Sheet }) => (r.q === 1 ? <>{r.p}</> : <span className="fr"><sup>{r.p}</sup>⁄<sub>{r.q}</sub></span>);
const [L, S] = [60, 760];

/** The reader names a fraction as the least upper bound of the lower crowd, and the page names one that refutes it. */
export default function Border() {
  const [r, set] = useState<Sheet>({ p: 3, q: 2 });
  const [tries, setTries] = useState(0);
  const better = closer(r);
  const low = off(r) < 0;
  const [a, b] = [r.p / r.q, better.p / better.q];
  // The window holds both fractions and the border, with some room.
  const [lo, hi] = [Math.min(a, b, Math.SQRT2), Math.max(a, b, Math.SQRT2)];
  const [from, wide] = [lo - (hi - lo) * 0.3, (hi - lo) * 1.6];
  const X = (x: number) => L + ((x - from) / wide) * S;
  const full = better.q > 1e6;
  const mine = (p: number, q: number) => (set({ p, q }), setTries(0));
  return (
    <>
      <p>
        Name a fraction that shall be the least upper bound of the lower crowd: <Scrub value={r.p} min={0} max={Math.max(40, r.p)} label="Numerator" on={(p) => mine(p, r.q)} /> / <Scrub value={r.q} min={1} max={Math.max(30, r.q)} label="Denominator" on={(q) => mine(r.p, q)} />.
      </p>
      <svg viewBox="0 0 880 150" className="art" role="img" aria-label={`${r.p}/${r.q} is ${low ? "below" : "above"} the border, and ${better.p}/${better.q} lies between`}>
        <path className="crowd-low" d={`M${L} 84H${X(Math.SQRT2)}`} />
        <path className="crowd-high" d={`M${X(Math.SQRT2)} 84H${L + S}`} />
        <path className="goal" d={`M${X(Math.SQRT2)} 40V128`} />
        <circle className="dot-a" cx={X(a)} cy={84} r={9} />
        <circle className="dot-b" cx={X(b)} cy={84} r={9} />
        <text x={X(a)} y={46} className="lab">
          yours
        </text>
        <text x={X(b)} y={126} className="lab">
          mine
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">
          {low ? "Yours is not an upper bound." : "Yours is an upper bound, but not the least."}
        </p>
        <p>
          The square of <Fraction r={r} /> is {low ? "less" : "greater"} than 2. Take <Fraction r={better} />. {low ? "It is positive and its square is less than 2, so it belongs to the lower crowd. And it is larger than yours." : "It is positive and its square is still greater than 2, so it is an upper bound as well. And it is smaller than yours."}
        </p>
        <p>{full ? "The page stops here, for its numbers become too long. The step goes on for ever." : tries ? `You have taken my fraction ${tries === 1 ? "once" : `${tries} times`}, and it was not the last.` : ""}</p>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" disabled={full} onClick={() => (set(better), setTries(tries + 1))}>
          Then I name yours, <Fraction r={better} />
        </button>
      </p>
    </>
  );
}
