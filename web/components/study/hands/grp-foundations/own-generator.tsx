"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { order, power, size, units, upTo } from "./groups";
import { factored } from "./integers";
import { Arrow, Dial, hour, raised } from "./parts";
import { and, count, sup } from "./said";

const LATER = [[17, "2"], [23, "2"], [15, "2"]] as const;

/** Does this unit generate all units modulo n? It begins with 2 modulo `first`. Only the exponents N/q have to be tested, where N is the number of units. */
export default function OwnGenerator({ first = 13, others = "3" }: { first?: number | string; others?: string }) {
  const [{ n, g }, put] = useState({ n: +first, g: "2" });
  const given = [[+first, "2"], [+first, String(others)], ...LATER].map(([m, u]) => ({ n: +m, g: String(u) }));
  const G = units(n);
  const N = size(G);
  const at = Math.max(0, G.names.indexOf(g));
  const name = G.names[at];
  const l = order(G, at);
  const tests = factored(N).map(([q]) => ({ q, k: N / q, v: power(G, at, N / q) }));
  const all = upTo(N).filter((x) => order(G, x) === N);
  const walk = upTo(l).map((i) => power(G, at, i));
  const failed = tests.filter((t) => t.v === 0);
  return (
    <>
      <Choose names={given.map((x) => `${x.g} modulo ${x.n}`)} at={given.findIndex((x) => x.n === n && x.g === name)} on={(i) => put(given[i])} label="A unit to begin with" />
      <p>
        The units modulo <Scrub value={n} min={3} max={24} label="The modulus" on={(v) => put({ n: v, g })} />. There are {N}. Touch one to test it.
      </p>
      <div className="duo">
        <Dial names={G.names} look={(i) => (walk.includes(i) ? "on" : undefined)} now={at} pick={(i) => put({ n, g: G.names[i] })} label={`The units modulo ${n}. The powers of ${name} are ${walk.map((x) => G.names[x]).join(", ")}.`}>
          {l > 1 && walk.map((x) => <Arrow key={x} from={hour(x, N)} to={hour(G.times(x, at), N)} head={l !== 2} look="on" />)}
        </Dial>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">{l === N ? `${name} generates all ${N} units.` : `${name} does not generate them.`}</p>
          <ul className="holds">
            {tests.map((t) => (
              <li key={t.q} data-no={t.v === 0 || undefined}>
                <span>{raised(`For the prime ${t.q}: ${name}${sup(t.k)} = ${G.names[t.v]}${t.v ? ", not 1." : "."}`)}</span>
              </li>
            ))}
          </ul>
          <p>
            {l === N ? `${tests.length === 1 ? "This one test is" : "These tests are"} enough, for a proper divisor of ${N} divides ${and(tests.map((t) => t.k)).replace(" and ", " or ")}.` : `The order of ${name} divides ${failed[0].k}. In fact it is ${l}.`}
          </p>
          <p>{all.length ? `${count(all.length, "unit")} modulo ${n} ${all.length === 1 ? "passes" : "pass"} all tests: ${and(all.map((x) => G.names[x]))}.` : `Modulo ${n} no unit passes. The group is not cyclic, and ${n} is not a prime.`}</p>
        </div>
      </div>
    </>
  );
}
