"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { A4, D4, Q8, V4, census, generated, residues, size, units, upTo, type Group } from "./groups";
import { phi } from "./integers";
import { raised } from "./parts";
import { count, sup } from "./said";
import "./own-count.css";

const KINDS = ["residues, added", "units, multiplied", "quaternions", "even permutations of 1, 2, 3, 4", "e, a, b, c", "symmetries of a square"];
const FIXED: Record<number, Group> = { 2: Q8, 3: A4, 4: V4, 5: D4 };

/** The elements of a group sorted by their orders, in blocks (`orders`), or its subgroups sorted by their sizes (`subgroups`), beside the number of solutions of xᵈ = e. */
export default function OwnCount({ show = "orders", kind = 2 }: { show?: "orders" | "subgroups"; kind?: number | string }) {
  const [which, choose] = useState(+kind);
  const [n, setN] = useState(12);
  const g = FIXED[which] ?? (which ? units(n) : residues(n));
  const rows = census(g);
  const sum = which === 0;
  const tight = (i: number) => g.names[i].replaceAll(" ", "");
  /** The generators of each cyclic subgroup form one block. */
  const blocks = (these: number[]) => [...new Map(these.map((a) => [String(generated(g, [a])), a])).keys()].map((key) => these.filter((a) => String(generated(g, [a])) === key));
  const bad = rows.filter((r) => r.solutions > r.d);
  const cyclic = rows.at(-1)!.these.length > 0;
  const eq = (d: number) => (sum ? `${d === 1 ? "" : d}x = 0` : `x${d === 1 ? "" : sup(d)} = ${g.names[0]}`);
  return (
    <>
      <Choose names={KINDS} at={which} on={choose} label="Which group" />
      <p>
        {which < 2 ? (
          <>
            {which ? "The units" : "The residues"} modulo <Scrub value={n} min={1} max={24} label="The modulus" on={setN} />, with {which ? "multiplication" : "addition"}: {count(size(g), "element")}.
          </>
        ) : (
          `${which === 4 ? "The group of e, a, b, c with a² = b² = c² = e" : `${g.name[0].toUpperCase()}${g.name.slice(1)}`}: ${size(g)} elements.`
        )}
      </p>
      <div className="census">
        <span>d</span>
        <span>{show === "orders" ? "elements of order d, in blocks" : "subgroups with d elements"}</span>
        <span>solutions of {sum ? "dx = 0" : `xᵈ = ${g.names[0]}`}</span>
        {rows.map((r) => [
          <b key={`d${r.d}`}>{r.d}</b>,
          <div key={`b${r.d}`}>
            {show === "orders"
              ? r.these.length
                ? blocks(r.these).map((b) => (
                    <span key={b[0]} className="census__block">
                      {b.map((a) => (
                        <span key={a}>{tight(a)}</span>
                      ))}
                    </span>
                  ))
                : (
                    <span className="census__block" data-empty="" aria-label={`none, ${count(phi(r.d), "place")} empty`}>
                      {upTo(phi(r.d)).map((i) => (
                        <span key={i} />
                      ))}
                    </span>
                  )
              : r.subs.length
                ? r.subs.slice(0, 5).map((s) => (
                    <span key={String(s)} className="census__block">
                      {s.length === size(g) && s.length > 4 ? <span>the whole group</span> : (s.length > 6 ? [...s.slice(0, 5)] : s).map((a) => <span key={a}>{tight(a)}</span>)}
                      {s.length > 6 && s.length < size(g) && <span>…</span>}
                    </span>
                  ))
                : "none"}
            {show === "subgroups" && r.subs.length > 5 && ` and ${r.subs.length - 5} more`}
          </div>,
          <span key={`s${r.d}`} data-no={r.solutions > r.d || undefined}>
            {r.solutions}
            {r.solutions > r.d && ` > ${r.d}`}
          </span>,
        ])}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em", marginTop: "0.8em" } as React.CSSProperties}>
        <p className="big">{cyclic ? (show === "orders" ? "No frame is empty: the group is cyclic." : "One subgroup for each divisor: the group is cyclic.") : show === "orders" ? `The frame for ${size(g)} stays empty: the group is not cyclic.` : "The group is not cyclic."}</p>
        <p>
          {cyclic
            ? `For every d the equation has exactly d solutions. ${show === "orders" ? `Each order has one block, and the blocks together hold ${count(size(g), "element")}.` : "They are the subgroup with d elements, and so there is no room for a second one."}`
            : raised(`The equation ${eq(bad[0].d)} has ${bad[0].solutions} solutions. ${show === "orders" ? `Where there is an empty frame, another order must hold more than one block, for all ${size(g)} elements have to go somewhere.` : rows.find((r) => r.d === bad[0].d)!.subs.length > 1 ? `So there is room for more than one subgroup with ${bad[0].d} elements, and there are ${rows.find((r) => r.d === bad[0].d)!.subs.length}.` : "There would be room for more than one subgroup of this size."}`)}
        </p>
      </div>
    </>
  );
}
