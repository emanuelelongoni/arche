"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { mod, q } from "../lin-shared/exact";
import { Triple } from "../lin-shared/parts";
import { exact, ofVector, remainder } from "../lin-shared/poly";
import { Polynomial } from "../lin-shared/written";
import { combined, order } from "./columns";
import "../lin-invariant/invariant.css";

const MAPS = [
  { name: "a quarter turn", a: [[0, -1], [1, 0]] },
  { name: "a shear", a: [[1, 1], [0, 1]] },
  { name: "1 and 2", a: [[1, 0], [0, 2]] },
  { name: "twice", a: [[2, 0], [0, 2]] },
];

/** A whole number times an element of ℤ/n, and beside it a polynomial times a vector: both see only a remainder. */
export default function TwoColumns() {
  const [n, setN] = useState(12);
  const [x, setX] = useState(2);
  const [m, setM] = useState(20);
  const [i, choose] = useState(0);
  const [v, pull] = useState([1, 1]);
  const [p, write] = useState([1, 2, 0, 3]);
  const y = x % n;
  const o = order(y, n);
  const { a } = MAPS[i];
  const f = ofVector(exact(a), v.map((c) => q(c)));
  const r = remainder(p.map((c) => q(c)), f);
  const w = combined(a, p, v);
  return (
    <div className="duo duo--even">
      <div>
        <p className="lab">whole numbers</p>
        <p>
          Modulo <Scrub value={n} min={2} max={24} px={16} label="The modulus n" on={setN} /> take <i>x</i> = <Scrub value={y} min={0} max={n - 1} px={16} label="The element x" on={setX} />, and multiply it by <Scrub value={m} min={-60} max={60} px={8} label="The whole number m" on={setM} />.
        </p>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">
            {signed(m)} <i>x</i> = {mod(m * y, n)}
          </p>
          <p>{o === 1 ? "Every number sends this x to 0." : `The smallest number that sends x to 0 is ${o}.`}</p>
          <p>
            Divided by {o}, the number {signed(m)} leaves the remainder {mod(m, o)}. And {mod(m, o)} <i>x</i> is the same: {mod(mod(m, o) * y, n)}.
          </p>
        </div>
      </div>
      <div>
        <p className="lab">polynomials</p>
        <Choose names={MAPS.map((g) => g.name)} at={i} on={choose} label="What t does" />
        <p>
          Take <i>v</i> = (
          {v.map((c, k) => (
            <span key={k}>
              {k > 0 && ", "}
              <Scrub value={c} min={-5} max={5} px={18} label={`v, entry ${k + 1}`} on={(to) => pull(v.map((b, j) => (j === k ? to : b)))} />
            </span>
          ))}
          ), and multiply it by{" "}
          {[3, 2, 1, 0].map((k) => (
            <span key={k} className="triple">
              {k < 3 && "+ "}
              <Scrub value={p[k]} min={-5} max={5} px={18} label={`p, at the power ${k}`} on={(to) => write(p.map((b, j) => (j === k ? to : b)))} />
              {k > 0 && (
                <>
                  {" "}
                  <i>t</i>
                  {k > 1 && <sup>{k}</sup>}
                </>
              )}{" "}
            </span>
          ))}
          .
        </p>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">
            <i>p v</i> = <Triple v={w} />
          </p>
          <p>
            {f.length === 1 ? (
              "Every polynomial sends this v to 0."
            ) : (
              <>
                The smallest polynomial that sends <i>v</i> to 0 is <Polynomial of={f} />.
              </>
            )}
          </p>
          <p>
            Divided by <Polynomial of={f} />, your polynomial leaves the remainder <Polynomial of={r} />. And this times <i>v</i> is the same: <Triple v={combined(a, r.map(([c]) => c), v)} />.
          </p>
        </div>
      </div>
    </div>
  );
}
