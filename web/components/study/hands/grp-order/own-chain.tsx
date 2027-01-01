"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { gcd, upTo } from "../grp-foundations/groups";
import { Arrow, Dial, hour } from "../grp-foundations/parts";
import { count } from "../grp-foundations/said";
import { chain } from "./sets";

/** Some residues are made equal: 0 and a, 0 and b. What else becomes equal, and by which chain? */
export default function OwnChain() {
  const [{ n, a, b, x, y }, put] = useState({ n: 12, a: 4, b: 6, x: 0, y: 2 });
  const set = (c: Partial<{ n: number; a: number; b: number; x: number; y: number }>) => put((o) => ({ ...o, ...c }));
  const d = [a, b].reduce(gcd, n);
  const way = chain(n, a, b, x, y);
  const places = [x, ...(way ?? []).map((s) => s.to)];
  const [ones, twos] = [0, 1].map((by) => (way ?? []).filter((s) => s.by === by).length);
  const [da, db] = [gcd(n, a), gcd(n, b)];
  const near = (v: number) => Math.min(v, n - 1);
  return (
    <>
      <p>
        In ℤ/
        <Scrub value={n} min={1} max={24} label="The modulus" on={(v) => put((o) => ({ n: v, a: Math.min(o.a, v - 1), b: Math.min(o.b, v - 1), x: Math.min(o.x, v - 1), y: Math.min(o.y, v - 1) }))} /> let 0 and <Scrub value={a} min={0} max={n - 1} label="The first number to become 0" on={(v) => set({ a: v })} /> become equal, and also 0 and <Scrub value={b} min={0} max={n - 1} label="The second number to become 0" on={(v) => set({ b: v })} />. Is <Scrub value={x} min={0} max={n - 1} label="The start of the chain" on={(v) => set({ x: v })} /> then equal to <b>{near(y)}</b>? Touch another number to ask for it.
      </p>
      <div className="duo">
        <Dial names={upTo(n).map(String)} look={(i) => (places.includes(i) ? "on" : (i - x) % d === 0 ? "soft" : undefined)} now={y} pick={(i) => set({ y: i })} label={`The residues modulo ${n}. With ${x} belong ${upTo(n).filter((i) => (i - x) % d === 0).join(", ")}.`}>
          {(way ?? []).map((s, i) => (
            <Arrow key={i} from={hour(places[i], n)} to={hour(s.to, n)} look={s.by ? "soft" : "on"} />
          ))}
        </Dial>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{!way ? `${x} and ${y} stay different.` : way.length ? `${places.join(" ~ ")}` : `${x} is equal to itself.`}</p>
          <p>
            {!way
              ? "No chain leads from one to the other."
              : way.length
                ? `A chain with ${count(way.length, "step")}. ${ones && twos ? "Both conditions are responsible: neither of them alone leads there in this way." : `Only the ${ones ? "first" : "second"} condition is used.`}`
                : "The chain has no step."}
          </p>
          <p>
            The first condition alone relates what is equal modulo {da}, the second what is equal modulo {db}. Both together: equal modulo {d}. {d === 1 ? "So everything becomes equal." : `So ${d} classes are left.`}
          </p>
        </div>
      </div>
    </>
  );
}
