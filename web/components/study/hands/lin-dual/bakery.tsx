"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { and } from "../lin-shared/parts";
import "./dual.css";

const KINDS = ["loaf", "cake"];
const THINGS = ["flour", "eggs"];

/** An order goes forward to the ingredients, and prices come back to the order. The price of the order is the same on both ways. */
export default function Bakery() {
  const [a, set] = useState([[1, 1], [0, 3]]);
  const [v, order] = useState([4, 2]);
  const [g, price] = useState([2, 1]);
  const need = a.map((r) => r[0] * v[0] + r[1] * v[1]);
  const back = [0, 1].map((j) => g[0] * a[0][j] + g[1] * a[1][j]);
  const total = need[0] * g[0] + need[1] * g[1];
  const pull = (value: number, label: string, on: (n: number) => void) => <Scrub value={value} min={-9} max={9} px={18} label={label} on={on} />;
  const change = (l: number[], i: number) => (n: number) => l.map((o, k) => (k === i ? n : o));
  const minus = (n: number) => (n < 0 ? `−${-n}` : `${n}`);
  const sum = (x: number[], y: number[]) => `${minus(x[0])} · ${minus(y[0])} + ${minus(x[1])} · ${minus(y[1])}`;
  return (
    <>
      <div className="bakery">
        <span />
        <span className="lab">a loaf</span>
        <span className="lab">a cake</span>
        <span className="lab">needed</span>
        <span className="lab">price</span>
        <span className="lab">order</span>
        {v.map((n, j) => (
          <span key={j}>{pull(n, `Order: ${KINDS[j]}`, (to) => order(change(v, j)(to)))}</span>
        ))}
        <span />
        <span />
        {a.map((r, i) => (
          <div key={i} className="bakery__row">
            <span className="lab">{THINGS[i]}</span>
            {r.map((n, j) => (
              <span key={j} className="bakery__in">
                {pull(n, `${THINGS[i]} for a ${KINDS[j]}`, (to) => set(a.map((s, k) => (k === i ? change(s, j)(to) : s))))}
              </span>
            ))}
            <b>{minus(need[i])}</b>
            <span>{pull(g[i], `Price of ${THINGS[i]}`, (to) => price(change(g, i)(to)))}</span>
          </div>
        ))}
        <span className="lab">cost</span>
        {back.map((n, j) => (
          <b key={j} data-back="">
            {minus(n)}
          </b>
        ))}
        <span />
        <span />
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">The order costs {minus(total)}, on both ways.</p>
        <p>
          Forward, along the rows: the order needs {and(THINGS.map((t, i) => `${minus(need[i])} ${i ? t : "kg of flour"}`))}, and {sum(need, g)} = {minus(total)}.
        </p>
        <p>
          Back, down the columns: a loaf costs {minus(back[0])} and a cake {minus(back[1])}, and {sum(back, v)} = {minus(total)}.
        </p>
      </div>
    </>
  );
}
