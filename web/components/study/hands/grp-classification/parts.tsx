"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { Tap, count } from "../grp-permutations/draw";
import { split, twos } from "./orders";
import "./classification.css";

type V = [number, number];
/** A map of the pairs modulo m that is its own inverse: what it leaves alone, what it inverts, and an element as a sum of the two. */
export default function Parts() {
  const [{ m, does, v }, set] = useState({ m: 5, does: 2, v: [2, 0] as V });
  const { f, plus, minus, both, sum } = split(m, does);
  const has = (l: V[], x: V) => l.some((y) => y[0] === x[0] && y[1] === x[1]);
  // The residue 0 is in the middle of the row, or left of the middle if m is even.
  const low = Math.floor((m - 1) / 2);
  const near = (a: number) => (a > m - 1 - low ? a - m : a);
  const step = 300 / m;
  const at = ([a, b]: V) => [Math.round((near(a) + low + 0.5) * step * 10) / 10, Math.round((m - low - near(b) - 0.5) * step * 10) / 10];
  const say = ([a, b]: V) => `(${signed(near(a))}, ${signed(near(b))})`;
  const two = sum(v);
  const r = Math.min(21, step * 0.36);
  // Every sum of the two parts is written in as many ways as there are elements in both.
  const all = plus.length * minus.length === m * m * both.length;
  return (
    <>
      <p>
        P consists of the pairs of residues modulo <Scrub value={m} min={2} max={7} px={26} label="Modulo" on={(n) => set({ m: n, does, v: [n % 2 ? 2 : 1, 0] })} />, with addition. What does b do to them?
      </p>
      <Choose names={["nothing", "inverts the second", "exchanges the two", "inverts both"]} at={does} on={(i) => set({ m, does: i, v })} label="What b does to a pair" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square rings" role="group" aria-label="The elements of P">
          {two && [0, 1].every((i) => near(two[0][i]) + near(two[1][i]) === near(v[i])) && <path className="sumway" d={`M${at([0, 0]).join(" ")}L${at(two[0]).join(" ")}L${at(v).join(" ")}L${at(two[1]).join(" ")}Z`} />}
          {twos(m).map((x) => {
            const [a, b] = at(x);
            const [p, q] = [has(plus, x), has(minus, x)];
            return (
              <Tap key={x.join()} x={a} y={b} r={step / 2} label={say(x)} pressed={x[0] === v[0] && x[1] === v[1]} on={() => set({ m, does, v: x })}>
                <circle r={r} className={`spot ${p && q ? "is-both" : p ? "is-plus" : q ? "is-minus" : ""} ${x[0] === v[0] && x[1] === v[1] ? "is-now" : ""}`} />
              </Tap>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p className="big">
            {!all ? "The sums of the two parts do not fill P." : both.length === 1 ? `${plus.length} · ${minus.length} = ${m * m}: the sums of the two parts fill P, each in one way.` : `The sums of the two parts fill P, each in ${both.length} ways.`}
          </p>
          <p className="key">
            <span><i className="part-plus" />left alone: {plus.length}</span>
            <span><i className="part-minus" />inverted: {minus.length}</span>
            <span><i className="part-both" />of these in both: {both.length}</span>
          </p>
          <p>
            b takes {say(v)} to {say(f(v))}. {two ? `And ${say(v)} = ${say(two[0])} + ${say(two[1])}, where b leaves the first alone and inverts the second.` : `${say(v)} is not a sum of one that is left alone and one that is inverted. In a sum (u, u) + (w, −w) the two coordinates add up to 2u, and here they add up to an odd number.`}
          </p>
          <p>Let b have order 2, and let G be the semidirect product of P and the group of e and b. Then outside P there {minus.length === 1 ? "is" : "are"} {count(minus.length, "element")} of order 2, one for each inverted element.</p>
        </div>
      </div>
    </>
  );
}
