"use client";

import { useMemo, useState } from "react";
import { Choose } from "../kit";
import { after, cycles, order, upTo, type Perm } from "../grp-permutations/perm";
import { GROUPS, leak } from "./few";
import "./few.css";

type Which = keyof typeof GROUPS;
const NAMES: Record<Which, string> = { s5: "all permutations of five things", a5: "the even ones", f20: "the twenty maps modulo 5", psl: "PSL₂(𝔽₇)" };
const point = (which: Which) => (x: number) => (which === "psl" ? (x === 7 ? "∞" : x) : which === "f20" ? x : x + 1);

/** What is put together at the beginning: two unions whose size divides the order, or nearly. */
const FIRST: Record<Which, number[]> = { s5: [2, 5], a5: [3], f20: [1], psl: [2, 3] };

/** The classes of a group as blocks. The reader puts some together, and is told whether this can be, and is, a normal subgroup. */
export default function Unions({ of = "s5 a5" }: { of?: string }) {
  const kinds = of.split(" ") as Which[];
  const [{ which, on }, set] = useState({ which: kinds[0], on: FIRST[kinds[0]] });
  const g = useMemo(() => GROUPS[which](), [which]);
  const sizes = g.classes.map((c) => c.length);
  const all = sizes.reduce((a, b) => a + b, 0);
  const chosen = useMemo(() => new Set([0, ...on]), [on]);
  const size = [...chosen].reduce((t, i) => t + sizes[i], 0);
  const out = useMemo(() => (all % size ? null : leak(g, chosen)), [g, chosen, all, size]);
  /** How many of all unions with e pass the test by sizes. */
  const pass = useMemo(() => upTo(2 ** (sizes.length - 1)).filter((bits) => all % sizes.slice(1).reduce((t, s, i) => t + ((bits >> i) & 1) * s, 1) === 0).length, [sizes, all]);
  const say = (p: Perm) =>
    cycles(p)
      .filter((c) => c.length > 1)
      .map((c) => `(${c.map(point(which)).join("\u2009\u00a0")})`)
      .join("") || "e";
  return (
    <>
      {kinds.length > 1 && <Choose names={kinds.map((x) => NAMES[x])} at={kinds.indexOf(which)} on={(i) => set({ which: kinds[i], on: FIRST[kinds[i]] })} label="Which group" />}
      <p>Press classes to put them together with the identity. Can this be a normal subgroup?</p>
      <div className="union" role="group" aria-label="The classes">
        {g.classes.map((c, i) => (
          <button key={`${which} ${i}`} type="button" disabled={!i} aria-pressed={chosen.has(i)} style={{ "--size": c.length } as React.CSSProperties} onClick={() => set({ which, on: on.includes(i) ? on.filter((x) => x !== i) : [...on, i] })}>
            <b>{c.length}</b>
            <small>{!i ? "e" : which === "psl" ? `order ${order(c[0])}` : say(c[0])}</small>
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">
          {chosen.size > 1 && `${[...chosen].sort((a, b) => a - b).map((i) => sizes[i]).join(" + ")} = `}
          {size}. {size === 1 ? "The set {e} is a normal subgroup." : all % size ? `This does not divide ${all}.` : out ? `This divides ${all}, and still it is no subgroup.` : size === all ? "The whole group, which is normal in itself." : "A normal subgroup."}
        </p>
        <p>
          {all % size
            ? `${all} = ${Math.floor(all / size)} · ${size} + ${all % size}. So no product has to be computed.`
            : out
              ? `${say(out[0])} and ${say(out[1])} belong to it, and their product ${say(after(out[0], out[1]))} does not.`
              : size === 1 || size === all
                ? `Every group has ${size === 1 ? "this one" : "it"}. What about something in between?`
                : `Every product of two of its ${size} elements belongs to it again. As the group is finite, the inverses do too, since they are powers.`}{" "}
          In all there are {2 ** (sizes.length - 1)} ways to choose, and in {pass} of them the size divides {all}.
        </p>
      </div>
    </>
  );
}
