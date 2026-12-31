"use client";

import type { CSSProperties } from "react";
import { Choose, Scrub, kept } from "../kit";
import { ALL, CLOCKS, clashes, mod, same } from "./hours";
import { Hours, around } from "./parts";

const by = (x: number) => CLOCKS.map((n) => mod(x, n));
const GIVEN = [
  { name: "the sum of factorials", r: by(10) },
  { name: "turn back", r: by(-1) },
  { name: "nothing moves, but on 8", r: CLOCKS.map((n) => (n === 8 ? 0 : 1)) },
  { name: "halving, where it can be", r: CLOCKS.map((n) => (n === 3 ? 2 : 0)) },
];
const own = kept<{ r: number[] }>({ r: GIVEN[0].r });

function Says({ r }: { r: number[] }) {
  const c = clashes(r);
  if (!c.length) {
    const x = same(r);
    return (
      <>
        <p className="big">Your values fit together.</p>
        <p>
          On these clocks your rule multiplies by {x}. So do {x + ALL}, {x + 2 * ALL} and {x - ALL < 0 ? `−${ALL - x}` : x - ALL}, and in general the integers with the remainder {x} modulo {ALL}, and no others.
        </p>
      </>
    );
  }
  const { from, to } = c[0];
  const [a, b] = [r[CLOCKS.indexOf(from)], r[CLOCKS.indexOf(to)]];
  return (
    <>
      <p className="big">
        The clocks with {from} and {to} hours disagree.
      </p>
      <p>
        Taking remainders from {from} hours to {to} sends 1 to 1. So it has to send {a} to {b}, but it sends {a} to {mod(a, to)}. {c.length > 1 ? `${c.length === 2 ? "One more such map refutes" : `${c.length - 1} more such maps refute`} your values.` : "The other maps that take remainders agree with your values."}
      </p>
    </>
  );
}

/** The reader says what becomes of 1 on six clocks, and the maps between the clocks judge. */
export default function Fit() {
  const { r } = own.use();
  const c = clashes(r);
  const off = c.length ? [c[0].from, c[0].to] : [];
  return (
    <>
      <p>What shall become of 1? Pull the numbers.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.r.join() === r.join())} on={(i) => own.set({ r: GIVEN[i].r })} label="Values to begin with" />
      <div className="dials">
        {CLOCKS.map((n, i) => {
          const [x, y] = around(r[i], n, 62);
          return (
            <div key={n} data-off={off.includes(n) || undefined}>
              <svg viewBox="-86 -86 172 172" className="art art--square" aria-hidden="true">
                <Hours n={n} r={62} kind={(h) => (h === r[i] ? (off.includes(n) ? "found" : "dot-a") : "")} named={() => false} />
                <path d={`M0 0L${x} ${y}`} className="hand" />
              </svg>
              {n} hours:
              <br />1 ↦ <Scrub value={r[i]} min={0} max={n - 1} px={22} label={`What becomes of 1 on ${n} hours`} on={(v) => own.set({ r: r.map((u, j) => (j === i ? v : u)) })} />
            </div>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as CSSProperties}>
        <Says r={r} />
      </div>
    </>
  );
}
