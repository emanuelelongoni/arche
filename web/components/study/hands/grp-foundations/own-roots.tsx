"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { mod, upTo } from "./groups";
import { isPrime, roots } from "./integers";
import { Dial } from "./parts";
import { and, count } from "./said";

const GIVEN = [
  { n: 8, b: 0, c: -1, name: "x² − 1 modulo 8" },
  { n: 7, b: 0, c: -1, name: "x² − 1 modulo 7" },
  { n: 6, b: 1, c: 0, name: "x² + x modulo 6" },
  { n: 9, b: 0, c: 0, name: "x² modulo 9" },
];
const term = (k: number, x: string) => (k ? ` ${k < 0 ? "−" : "+"} ${x && Math.abs(k) === 1 ? "" : Math.abs(k)}${x}` : "");

/** The roots of a polynomial of degree 2, modulo a number that need not be prime. */
export default function OwnRoots() {
  const [{ n, b, c }, put] = useState(GIVEN[0]);
  const set = (x: Partial<{ n: number; b: number; c: number }>) => put((o) => ({ ...o, ...x }));
  const { all, pair } = roots(n, mod(b, n), mod(c, n));
  const f = `x²${term(b, "x")}${term(c, "")}`;
  const prime = isPrime(n);
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.n === n && g.b === b && g.c === c)} on={(i) => put(GIVEN[i])} label="A polynomial to begin with" />
      <p>
        <i>f</i>(<i>x</i>) = <i>x</i>² + <Scrub value={b} min={-9} max={9} label="The coefficient of x" on={(v) => set({ b: v })} /> <i>x</i> + <Scrub value={c} min={-9} max={9} label="The constant term" on={(v) => set({ c: v })} />, modulo <Scrub value={n} min={2} max={24} label="The modulus" on={(v) => set({ n: v })} />. The dark residues are its roots.
      </p>
      <div className="duo">
        <Dial names={upTo(n).map(String)} look={(i) => (all.includes(i) ? "on" : undefined)} label={`The residues modulo ${n}. Roots are ${all.join(", ") || "none"}.`} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            {all.length ? `${f} has ${count(all.length, "root")}` : `${f} has no root`} modulo {n}.
          </p>
          <p>
            {pair
              ? `Take the roots r = ${pair.s} and x = ${pair.r}. Then f(x) − f(r) = (x − r)(x + r${b ? ` ${b < 0 ? "−" : "+"} ${Math.abs(b)}` : ""}) is ${pair.u} · ${pair.v} = ${pair.u * pair.v}. This is 0 modulo ${n}, but no factor is.`
              : prime
                ? `${n} is a prime. Whatever b and c you choose, there will be no third root.`
                : `${n} is not a prime. So the theorem promises nothing here, although this polynomial does no harm.`}
          </p>
          <p>{all.length > 2 && `So there are more roots than the degree 2 allows modulo a prime: ${and(all)}.`}</p>
        </div>
      </div>
    </>
  );
}
