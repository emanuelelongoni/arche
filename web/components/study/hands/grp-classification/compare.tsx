"use client";

import { useMemo, useState } from "react";
import { Choose } from "../kit";
import { list } from "../grp-permutations/draw";
import { Raised } from "./raised";
import { SMALL, counted } from "./small";
import "./classification.css";

const ORDERS = Object.keys(SMALL).map(Number);
const WORDS: Record<number, string> = { 2: "two", 5: "five", 14: "fourteen" };

/** Two groups with equally many elements side by side: orders, squares, commuting pairs. */
export default function Compare() {
  const [{ n, two }, set] = useState({ n: 16, two: [1, 10] });
  const all = useMemo(() => SMALL[n].map(([, g]) => counted(g)), [n]);
  const [a, b] = two.map((i) => all[i]);
  const orders = [...new Set([...a.orders.keys(), ...b.orders.keys()])].sort((x, y) => x - y);
  const differ = orders.filter((o) => a.orders.get(o) !== b.orders.get(o));
  const rows: [string, number, number][] = [...orders.map((o) => [`elements of order ${o}`, a.orders.get(o) ?? 0, b.orders.get(o) ?? 0] as [string, number, number]), ["squares", a.squares, b.squares], ["commuting pairs", a.pairs, b.pairs]];
  const late = [a.squares !== b.squares && "the number of squares", a.pairs !== b.pairs && "the number of commuting pairs"].filter(Boolean) as string[];
  return (
    <>
      <p>Take two groups with equally many elements.</p>
      <Choose names={ORDERS} at={ORDERS.indexOf(n)} on={(i) => set({ n: ORDERS[i], two: ORDERS[i] === 8 ? [3, 4] : [0, 1] })} label="How many elements" />
      <div className="chips" role="group" aria-label="The groups with so many elements">
        {SMALL[n].map(([name], i) => (
          <button key={name} type="button" aria-pressed={two.includes(i)} onClick={() => !two.includes(i) && set({ n, two: [two[1], i] })}>
            {name}
          </button>
        ))}
      </div>
      <div className="duo duo--even">
        <div className="counted" role="table" aria-label="What is counted" style={{ "--cols": "1.5fr 1fr 1fr" } as React.CSSProperties}>
          <div role="row">
            <span role="columnheader">number of</span>
            {two.map((i) => (
              <span role="columnheader" key={i}>
                {SMALL[n][i][0]}
              </span>
            ))}
          </div>
          {rows.map(([what, x, y]) => (
            <div role="row" key={what}>
              <span role="rowheader">{what}</span>
              <span role="cell" data-differs={x !== y || undefined}>
                {x}
              </span>
              <span role="cell" data-differs={x !== y || undefined}>
                {y}
              </span>
            </div>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p className="big">{differ.length ? "The numbers for the orders differ." : "Each order occurs equally often."}</p>
          <p>{differ.length ? `The numbers of elements of order ${list(differ)} are different.` : `But ${list(late)} ${late.length > 1 ? "differ" : "differs"}. So the groups are not isomorphic.`}</p>
          {two.map((i) => SMALL[n][i][2] && (
            <p key={i}>
              {SMALL[n][i][0]} is {SMALL[n][i].at(2)?.toString().startsWith("the") ? "the group of " : ""}
              <Raised>{`${SMALL[n][i][2]}.`}</Raised>
            </p>
          ))}
          <p>{n === 16 ? "Among the fourteen groups there are seven pairs of different groups in which each order occurs equally often. No two of the fourteen agree in everything in the table." : `The numbers of elements of each order already tell the ${WORDS[SMALL[n].length]} groups with ${n} elements apart.`}</p>
        </div>
      </div>
    </>
  );
}
