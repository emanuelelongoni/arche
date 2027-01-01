"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { q } from "../lin-shared/exact";
import { Combination, and } from "../lin-shared/parts";
import { FIRST, free, made, type Seat, type V3 } from "./chairs-rule";
import "./dimension.css";

const NEXT: V3[] = [[1, 1, 0], [0, 1, 1], [1, 0, 1], [1, 1, 1]];
const X = [undefined, <i key={1}>x</i>, <i key={2}>x²</i>];
const Poly = ({ v }: { v: V3 }) => <Combination of={v.map((n, i) => ({ c: q(n), v: X[i] }))} />;
/** How a member is written behind its coefficient: a number or a sum in brackets, and 1 not at all. */
const member = (v: V3) => (v.join() === "1,0,0" ? undefined : v[0] || v[1] * v[2] || v[1] + v[2] !== 1 ? <span className="triple">(<Poly v={v} />)</span> : <Poly v={v} />);

/** Three chairs with 1, x and x². With `one` a new vector asks who can leave, with `all` the newcomers take the chairs one after the other. */
export default function Chairs({ show = "one" }: { show?: "one" | "all" }) {
  const [seats, sit] = useState<Seat[]>(FIRST);
  const [k, count] = useState(0);
  const [v, set] = useState<V3>(NEXT[0]);
  const c = made(seats, v);
  const can = free(seats, v);
  const all = show === "all";
  const left = seats.filter((s) => s.kind === "w").length;
  const take = (i: number) => {
    if (!can.includes(i)) return;
    sit(seats.map((s, j) => (j === i ? { kind: "u", no: k + 1, v } : s)));
    count(k + 1);
    set(NEXT[k + 1]);
  };
  const again = () => {
    sit(FIRST);
    count(0);
    set(NEXT[0]);
  };
  const name = <i>{all ? <>u<sub>{k + 1}</sub></> : "v"}</i>;
  return (
    <>
      <p>
        {all ? `Newcomer number ${k + 1} is ` : "Your new vector is "}
        {name} ={" "}
        {v.map((n, i) => (
          <span key={i}>
            {i > 0 && " + "}
            <Scrub value={n} min={-9} max={9} px={16} label={`The new vector, number ${i + 1}`} on={(to) => set(v.map((o, j) => (j === i ? to : o)) as V3)} />
            {i > 0 && <>&thinsp;{X[i]}</>}
          </span>
        ))}
        . {all ? "Touch a chair to seat it there." : "Who can leave a chair for it?"}
      </p>
      <div className="chairs">
        {seats.map((s, i) => {
          const ok = can.includes(i);
          const word = s.kind === "u" ? "has come in, and stays" : ok ? "can stand up" : "must stay";
          const inside = (
            <>
              <span className="chairs__who">
                <Poly v={s.v} />
              </span>
              <span className="chairs__word">{word}</span>
            </>
          );
          return all ? (
            <button key={i} type="button" data-kind={s.kind} data-can={ok || undefined} aria-disabled={!ok} aria-label={`Chair ${i + 1}: ${word}`} onClick={() => take(i)}>
              {inside}
            </button>
          ) : (
            <div key={i} data-kind={s.kind} data-can={ok || undefined}>
              {inside}
            </div>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": all ? "9em" : "7em" } as React.CSSProperties}>
        <p className="big">
          {can.length
            ? all
              ? can.length === 1
                ? "One chair is open."
                : `${can.length === 2 ? "Two" : "Three"} chairs are open.`
              : <>{and(can.map((i) => <Poly key={i} v={seats[i].v} />))} can leave.</>
            : v.some(Boolean)
              ? "No chair is open: this newcomer is not independent of the others."
              : "The vector 0 finds no chair."}
        </p>
        <p>
          {v.some(Boolean) ? (
            <>
              {name} = <Combination of={c.map((n, i) => ({ c: n, v: member(seats[i].v) }))} />.{" "}
              {can.length
                ? all
                  ? "Whoever of the first three occurs here can be reached from the newcomer and the others."
                  : `${can.length === 3 ? "All three occur" : can.length === 2 ? "Only these two occur" : "Only this one occurs"} in it, with a number that is not 0. Only by such a number can one divide.`
                : left
                  ? "Only those who have come in occur here. Change the newcomer."
                  : "All three chairs are taken by newcomers. Whatever you choose, it is made of them."}
            </>
          ) : (
            "It is never a member of an independent family."
          )}
        </p>
        {all && k > 0 && (
          <button type="button" className="drill__link" onClick={again}>
            Begin again
          </button>
        )}
      </div>
    </>
  );
}
