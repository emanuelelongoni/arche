"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { eliminate, exact } from "./calc";
import "./few-digits.css";

/** A calculated number, as it stands: no digits are added, and a power of ten is written out as long as it is short. */
const n = (x: number) => {
  const [a, b] = Math.abs(x).toLocaleString("en", { maximumFractionDigits: 8, useGrouping: false }).split(".");
  return (x < 0 ? "−" : "") + a.replace(/\B(?=(\d{3})+(?!\d))/g, a.length > 4 ? "\u202f" : "") + (b ? `.${b}` : "");
};
const Row = ({ p, q, r }: { p: string; q: string; r: string }) => (
  <>
    <span>{p}</span>
    <i>x +</i>
    <span>{q}</span>
    <i>y =</i>
    <span>{r}</span>
  </>
);

/** Elimination for two equations with a small pivot, with as many digits as the reader allows, and the system that was really solved. */
export default function FewDigits() {
  const [k, setK] = useState(4);
  const [t, setT] = useState(3);
  const [order, setOrder] = useState(0);
  const p = Number(`1e-${k}`);
  const c = eliminate(p, t, order === 1);
  const e = exact(p);
  const same = c.back.every((z, i) => z === (order ? [p, 1, 1] : [1, 1, 2])[i]);
  const off = e && c.x !== null ? Math.max(Math.abs(c.x - e[0]), Math.abs(c.y! - e[1])) : 0;
  return (
    <>
      <p>
        The first coefficient is <Scrub value={-k} min={-6} max={0} px={24} show={(v) => n(Number(`1e${v}`))} label="The power of ten of the first coefficient" on={(v) => setK(-v)} />, and the machine keeps <Scrub value={t} min={2} max={8} px={24} label="Digits of the machine" on={setT} /> digits of every result.
      </p>
      <Choose names={["In this order", "With the equations exchanged"]} at={order} on={setOrder} label="Order of the equations" />
      <div className="duo duo--even">
        <div>
          <p className="lab">The question</p>
          <div className="eqs">
            {order ? <Row p="1" q="1" r="2" /> : <Row p={n(p)} q="1" r="1" />}
            {order ? <Row p={n(p)} q="1" r="1" /> : <Row p="1" q="1" r="2" />}
          </div>
          <p className="lab">The second one, after subtracting {n(c.l)} times the first, with rounding</p>
          <div className="eqs">
            <Row p="0" q={n(c.dd)} r={n(c.vv)} />
          </div>
          <p className="lab">What this second equation says, if one adds the first one back exactly</p>
          <div className="eqs">
            <Row p={n(c.back[0])} q={n(c.back[1])} r={n(c.back[2])} />
          </div>
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">
            {c.x === null ? "Nothing can be said." : `x = ${n(c.x)}, y = ${n(c.y!)}`}
          </p>
          <p>
            {c.x === null
              ? "The two equations have the same left side and different right sides. They have no solution, and no rounding is to blame."
              : `The exact answer, rounded to ${Math.max(t, 4)} decimal places, is x = ${n(Number(e![0].toFixed(Math.max(t, 4))))}, y = ${n(Number(e![1].toFixed(Math.max(t, 4))))}.`}
          </p>
          {c.x !== null && (
            <p>
              {off > 0.05
                ? `The second equation was x + y = 2. Beside ${n(c.l)} its numbers have no room in ${t} digits. The machine has solved another system.`
                : same
                  ? "The second equation is still what it was. The elimination has changed nothing in it."
                  : `The second equation has changed only a little, and so has the answer.${order ? "" : " Take a digit away, or make the pivot smaller."}`}
            </p>
          )}
        </div>
      </div>
    </>
  );
}
