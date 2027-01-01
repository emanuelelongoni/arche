"use client";

import { useState } from "react";
import { listed } from "../alg-shared/press";
import { Choose, Scrub } from "../kit";
import { HOURS, gcd, rowsOf } from "./heaps";
import "../alg-shared/small.css";

/** Heaps by value: the reader multiplies the clock by a number, or draws the borders of the grades. */
export default function ByValue() {
  const [which, pick] = useState(0);
  const [k, setK] = useState(2);
  const [pass, setPass] = useState(8);
  const [good, setGood] = useState(17);
  const clock = which === 0;
  const values = [...new Set(HOURS.map((h) => (h * k) % 12))].sort((a, b) => a - b);
  const heaps = clock
    ? values.map((v) => ({ name: `${v}`, of: HOURS.filter((h) => (h * k) % 12 === v).map(String), size: 12 / values.length }))
    : [
        { name: "failed", from: 0, to: pass - 1 },
        { name: "passed", from: pass, to: good - 1 },
        { name: "good", from: good, to: 20 },
      ]
        .filter((h) => h.to >= h.from)
        .map((h) => ({ name: h.name, of: [h.from === h.to ? `${h.from}` : `${h.from} to ${h.to}`], size: h.to - h.from + 1 }));
  const n = heaps.length;
  return (
    <>
      <Choose names={["a clock", "an exam"]} at={which} on={pick} label="Which map" />
      {clock ? (
        <p>
          Multiply the hours by <Scrub value={k} min={0} max={11} label="Factor" on={setK} />, and put two hours into one heap if they get the same value.
        </p>
      ) : (
        <p>
          One has passed from <Scrub value={pass} min={0} max={20} label="Points to pass" on={(v) => (setPass(v), setGood(Math.max(v, good)))} /> points on, and the result is good from <Scrub value={good} min={0} max={20} label="Points for a good result" on={(v) => (setGood(v), setPass(Math.min(v, pass)))} /> on.
        </p>
      )}
      <div className="duo duo--even">
        <div className="heaprow" style={{ minHeight: clock ? 190 : 90 }}>
          {heaps.map((h) => (
            <div key={h.name}>
              <div className="of" style={rowsOf(h.of.length)}>
                {h.of.map((m) => (
                  <span key={m}>{m}</span>
                ))}
              </div>
              <b>{h.name}</b>
            </div>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{n === 1 ? "One heap." : clock ? `${n} heaps of ${12 / n}.` : `${n} heaps, with ${listed(heaps.map((h) => h.size))} results.`}</p>
          {clock ? (
            <>
              <p>{n === 1 ? "Only the value 0 occurs. The heaps say no more than the values: nothing." : n === 12 ? "No two hours have the same value. The heaps are the hours, under other names." : `The heap of 0 consists of the multiples of ${n}. Move it along, and you have the others.`}</p>
              {n > 1 && <p>The heaps are added like the values {n > 6 ? "below them" : listed(values)}.</p>}
            </>
          ) : (
            <>
              <p>{n === 1 ? "Everybody has the same grade." : "The better of two results lies in the heap of the better grade. So the heaps are compared like the grades."}</p>
              {n > 1 && <p>Nobody can guess one heap from another one.</p>}
            </>
          )}
          <p>{clock && gcd(k, 12) !== k && n > 1 && n < 12 ? `The factor ${gcd(k, 12)} gives the same heaps and the same values, in another order.` : ""}</p>
        </div>
      </div>
    </>
  );
}
