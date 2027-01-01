"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { gcd } from "../numbers";
import { Fr, Say } from "../prob-shared/parts";
import { count, partners } from "./events";
import "../prob-chance/chance.css";
import "./independence.css";

const Part = ({ n, d }: { n: number; d: number }) => (n === 0 ? <>0</> : <Fr n={n / gcd(n, d)} d={d / gcd(n, d)} />);
const first = (n: number, k: number) => Array.from({ length: n }, (_, i) => i < k);

/** Two events on a fair die with n sides, chosen side by side, and the rectangle in which they are bands or steps. */
export default function OwnEvents() {
  const [a, setA] = useState(() => [false, true, false, true, false, true]);
  const [b, setB] = useState(() => first(6, 3));
  const c = count(a, b);
  const sides = (n: number) => {
    setA(Array.from({ length: n }, (_, i) => a[i] ?? false));
    setB(Array.from({ length: n }, (_, i) => b[i] ?? false));
  };
  const H = 170;
  const wide = (300 * c.A) / c.n;
  const inside = c.A ? c.both / c.A : 0;
  const outside = c.A < c.n ? (c.B - c.both) / (c.n - c.A) : 0;
  return (
    <>
      <p>
        My fair die has <Scrub value={c.n} min={2} max={12} px={20} label="Number of sides" on={sides} /> sides. Choose two events.
      </p>
      <div className="pi-sides" style={{ gridTemplateColumns: `1.4em repeat(${c.n}, minmax(0, 1fr))` }}>
        {([["A", a, setA], ["B", b, setB]] as const).map(([name, e, put]) => [
          <span key={name} className="pi-head">{name}</span>,
          ...e.map((on, i) => (
            <button key={name + i} type="button" aria-pressed={on} aria-label={`${i + 1} in ${name}`} onClick={() => put(e.map((x, j) => (j === i ? !x : x)))}>
              {i + 1}
            </button>
          )),
        ])}
      </div>
      <div className="duo">
        <svg viewBox="0 0 330 212" className="art" role="img" aria-label={`Two columns, A with the width ${c.A} of ${c.n} and not A. B fills ${c.both} of ${c.A} of the first and ${c.B - c.both} of ${c.n - c.A} of the second.`}>
          <rect className="pc-cell" x={15} y={10} width={300} height={H} />
          {c.both > 0 && <rect className="pc-heap" x={15} y={10 + H * (1 - inside)} width={wide} height={H * inside} />}
          {c.B > c.both && <rect className="pc-heap" x={15 + wide} y={10 + H * (1 - outside)} width={300 - wide} height={H * outside} />}
          {c.A > 0 && c.A < c.n && <path className="pi-line" d={`M${15 + wide} 10v${H}`} />}
          {c.A > 0 && <text className="pc-tick pc-tick--on" x={15 + wide / 2} y={202}>A</text>}
          {c.A < c.n && <text className="pc-tick" x={15 + (wide + 300) / 2} y={202}>not A</text>}
        </svg>
        <Say tall={14} narrow={22}>
          <p className="big">{c.free ? (c.sure ? "Independent, but one of them is no news." : "Independent!") : "Not independent."}</p>
          <p>
            A has the chance <Part n={c.A} d={c.n} />, and B has <Part n={c.B} d={c.n} />. The product is <Part n={c.A * c.B} d={c.n * c.n} />, and both together have <Part n={c.both} d={c.n} />.
          </p>
          <p>{c.sure ? "An event that is impossible or certain is independent of everything. Look for a better pair." : c.free ? "B fills the same part of both columns, and its border runs straight through." : "The dark part is B. It makes a step at the border of A."}</p>
          <p>
            There are {2 ** c.n} events on this die, and {partners(c.A, c.n)} of them are independent of your A.
          </p>
        </Say>
      </div>
    </>
  );
}
