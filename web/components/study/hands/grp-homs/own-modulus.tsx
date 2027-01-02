"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { order, power, size, units, upTo } from "../grp-foundations/groups";
import { factored, lcm } from "../grp-foundations/integers";
import { Arrow, Dial, hour } from "../grp-foundations/parts";
import { and, count, short } from "../grp-foundations/said";

const GIVEN = [[35, 2], [36, 5], [18, 5], [32, 5], [27, 2]].map(([n, g]) => ({ n, g }));

/** A modulus and a unit of the reader's own: what the unit is in each part, and whether one unit can reach all. */
export default function OwnModulus() {
  const [{ n, g }, put] = useState(GIVEN[0]);
  const G = units(n);
  const N = size(G);
  const at = Math.max(0, G.names.indexOf(String(g % n)));
  const name = G.names[at];
  const l = order(G, at);
  const walk = upTo(l).map((i) => power(G, at, i));
  const parts = factored(n).map(([p, k]) => {
    const q = p ** k;
    const Q = units(q);
    return { q, here: +name % q, o: order(Q, Q.names.indexOf(String(+name % q))), N: size(Q) };
  });
  const orders = upTo(N).map((x) => order(G, x));
  const most = Math.max(...orders);
  const best = upTo(N).filter((x) => orders[x] === N);
  const roots = upTo(N).filter((x) => G.times(x, x) === 0);
  return (
    <>
      <p>
        The units modulo <Scrub value={n} min={1} max={36} px={10} label="The modulus" on={(v) => put({ n: v, g })} />. Touch one, and see its powers.
      </p>
      <Choose names={GIVEN.map((x) => `${x.g} modulo ${x.n}`)} at={GIVEN.findIndex((x) => x.n === n && String(x.g) === name)} on={(i) => put(GIVEN[i])} label="A unit to begin with" />
      <div className="duo">
        <Dial names={G.names} look={(i) => (walk.includes(i) ? "on" : undefined)} now={at} pick={(i) => put({ n, g: +G.names[i] })} label={`The units modulo ${n}. The powers of ${name} are ${walk.map((x) => G.names[x]).join(", ")}.`}>
          {l > 1 && walk.map((x) => <Arrow key={x} from={hour(x, N)} to={hour(G.times(x, at), N)} head={l !== 2} look="on" />)}
        </Dial>
        <div className="duo__say" aria-live="polite" style={{ "--say": "20em" } as React.CSSProperties}>
          <p className="big">
            {name} has order {l}, and there {N === 1 ? "is one unit" : `are ${N} units`}.
          </p>
          {parts.length > 1 && (
            <ul className="holds holds--plain">
              {parts.map((p) => (
                <li key={p.q}>
                  <b>{p.q}</b>
                  <span>
                    There it is {p.here}, of order {p.o}. {p.N === 1 ? "That is the only unit." : `There are ${p.N} units.`}
                  </span>
                </li>
              ))}
            </ul>
          )}
          {parts.length > 1 && (
            <p>
              The least common multiple of {and(parts.map((p) => p.o))} is {parts.reduce((s, p) => lcm(s, p.o), 1)}.
            </p>
          )}
          {best.length ? (
            <p>
              The group is cyclic. {best.length === 1 ? `Only ${G.names[best[0]]} has all units as its powers.` : `${count(best.length, "unit")} have all units as their powers: ${short(best.map((x) => G.names[x]))}.`}
            </p>
          ) : (
            <p>
              No unit has an order above {most}. The group is not cyclic: {roots.length} units have the square 1, namely {and(roots.map((x) => G.names[x]))}, and a cyclic group has at most two such elements.
            </p>
          )}
        </div>
      </div>
    </>
  );
}
