"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { order, residues, size, units, upTo, type Group } from "../grp-foundations/groups";
import { and, beside } from "../grp-foundations/said";
import { respected } from "./maps";
import "./own-match.css";

const PAIRS: { g: Group; h: Group; name: string; start: number[] }[] = [
  { g: residues(4), h: units(5), name: "residues modulo 4, units modulo 5", start: [0, 1, 2, 3] },
  { g: residues(6), h: units(7), name: "residues modulo 6, units modulo 7", start: [0, 1, 2, 3, 4, 5] },
  { g: residues(4), h: units(8), name: "residues modulo 4, units modulo 8", start: [0, 1, 2, 3] },
  { g: residues(5), h: residues(5), name: "residues modulo 5, twice", start: [0, 2, 1, 3, 4] },
];

/** The reader gives new names to the elements of a group. How many products fit? */
export default function OwnMatch() {
  const [{ which, f, held, cell }, put] = useState({ which: 0, f: PAIRS[0].start, held: -1, cell: [1, 1] });
  const { g, h } = PAIRS[which];
  const all = upTo(size(g));
  const touch = (i: number) => {
    if (held < 0) return put({ which, f, held: i, cell });
    const next = [...f];
    [next[held], next[i]] = [f[i], f[held]];
    put({ which, f: next, held: -1, cell });
  };
  const good = respected(g, h, f);
  const fits = (a: number, b: number) => good.some(([x, y]) => x === a && y === b);
  const [a, b] = cell;
  const sum = (x: number, y: number) => `${g.names[x]} + ${g.names[y]}`;
  const times = (x: number, y: number) => (which === 3 ? `${h.names[x]} + ${h.names[y]}` : beside(h.names[x], h.names[y]).replace(/^(\d)(\d)$/, "$1 · $2"));
  const kept = all.every((x) => order(g, x) === order(h, f[x]));
  const sorted = (k: Group) => all.map((x) => order(k, x)).sort((x, y) => x - y);
  const same = String(sorted(g)) === String(sorted(h));
  const done = good.length === all.length ** 2;
  return (
    <>
      <Choose names={PAIRS.map((p) => p.name)} at={which} on={(i) => put({ which: i, f: PAIRS[i].start, held: -1, cell: [1, 1] })} label="Two groups" />
      <p>
        Above the elements of the first group, with addition. Below the names that they get{which === 3 ? "" : ", with multiplication"}. Touch two of them to exchange their new names.
      </p>
      <div className="match" role="group" aria-label="The new names">
        {all.map((i) => (
          <button key={i} type="button" aria-pressed={i === held} aria-label={`${g.names[i]} gets the name ${h.names[f[i]]}`} onClick={() => touch(i)}>
            <span>{g.names[i]}</span>
            <b>{h.names[f[i]]}</b>
          </button>
        ))}
      </div>
      <div className="duo">
        <div className="fit" role="group" aria-label="All pairs of elements" style={{ "--n": all.length } as React.CSSProperties}>
          {all.map((x) => all.map((y) => <button key={`${x},${y}`} type="button" aria-label={`${g.names[x]} and ${g.names[y]}: ${fits(x, y) ? "fits" : "does not fit"}`} data-fits={fits(x, y) || undefined} data-now={(x === a && y === b) || undefined} onClick={() => put({ which, f, held, cell: [x, y] })} />))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{done ? "All products fit. This is an isomorphism." : `${good.length} of ${all.length ** 2} products fit.`}</p>
          <p>
            {sum(a, b)} = {g.names[g.times(a, b)]} gets the name {h.names[f[g.times(a, b)]]}. The names of {g.names[a]} and {g.names[b]} give {times(f[a], f[b])} = {h.names[h.times(f[a], f[b])]}. {fits(a, b) ? "That fits." : "That does not fit."}
          </p>
          <p>
            {done
              ? "An element and its new name have the same order."
              : !same
                ? `You may go on trying. But the orders in the first group are ${and(sorted(g))}, and in the second ${and(sorted(h))}. So no names will do.`
                : kept
                  ? "Yet each element has the same order as its new name. This is not enough."
                  : `The orders do not fit yet: ${g.names[all.find((x) => order(g, x) !== order(h, f[x]))!]} has order ${order(g, all.find((x) => order(g, x) !== order(h, f[x]))!)}, and its new name has order ${order(h, f[all.find((x) => order(g, x) !== order(h, f[x]))!])}.`}
          </p>
        </div>
      </div>
    </>
  );
}
