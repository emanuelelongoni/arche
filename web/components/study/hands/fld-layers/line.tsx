"use client";

import { useState } from "react";
import { DIRECTIONS, own, total, type Mono } from "./lines";
import "./layers.css";

const name = ([a, b]: Mono) => {
  const pow = (v: string, n: number) => (n === 0 ? "" : n === 1 ? v : v + "²³⁴⁵⁶⁷⁸⁹"[n - 2]);
  const top = pow("x", Math.max(a, 0)) + pow("y", Math.max(b, 0)) || "1";
  return a < 0 ? `${top}/${pow("x", -a)}` : top;
};
const words = (c: Mono[]) => (c.length ? c.map(name).join(" + ") : "0");

/** The reader chooses the coefficient of a derivation in characteristic 2 and applies the derivation twice. */
export default function Line() {
  const [on, setOn] = useState([1]);
  const c = total(on.map((k) => DIRECTIONS[k]));
  const d = own(c);
  const closed = d.length === 0;
  const small = c.every(([a, b]) => a % 2 === 0 && b % 2 === 0);
  return (
    <>
      <p>
        Let <i>D</i> send <i>x</i> to 1 and <i>y</i> to <i>c</i>, modulo 2. Put <i>c</i> together:
      </p>
      <div className="choose" role="group" aria-label="The terms of c">
        {DIRECTIONS.map((m, k) => (
          <button key={k} type="button" aria-pressed={on.includes(k)} onClick={() => setOn(on.includes(k) ? on.filter((j) => j !== k) : [...on, k])}>
            <i>{name(m)}</i>
          </button>
        ))}
      </div>
      <dl className="lay__rows" aria-live="polite">
        <dt><i>c</i></dt>
        <dd><i>{words(c)}</i></dd>
        <dt><i>D</i>(<i>D</i>(<i>x</i>))</dt>
        <dd>0</dd>
        <dt><i>D</i>(<i>D</i>(<i>y</i>)) = <i>D</i>(<i>c</i>)</dt>
        <dd><i>{words(d)}</i></dd>
      </dl>
      <div aria-live="polite">
        <p className="big">{closed ? "D applied twice is 0. The line belongs to a field in between." : "D applied twice is no multiple of D. The line belongs to no field."}</p>
        <p>
          {closed
            ? <>The field is generated over <i>K</i> by <i>{small ? (c.length ? `y + (${words(c)})·x` : "y") : words(c)}</i>. Apply <i>D</i> to it and see.</>
            : <>What <i>D</i> sends to 0, <i>D</i> applied twice sends to 0 as well. So the two partial derivatives do so too, and only <i>K</i> remains.</>}
        </p>
      </div>
    </>
  );
}
