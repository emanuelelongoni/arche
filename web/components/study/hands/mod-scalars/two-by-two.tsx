"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { commuting, made, span, type Matrix } from "./matrices";
import "./mod-scalars.css";

const GIVEN: { name: string; a: Matrix; b: Matrix }[] = [
  { name: "triangular", a: [1, 0, 0, 0], b: [0, 1, 0, 0] },
  { name: "one operator", a: [1, 1, 0, 1], b: [1, 0, 0, 1] },
  { name: "diagonal", a: [1, 0, 0, 0], b: [0, 0, 0, 1] },
  { name: "all", a: [0, 1, 0, 0], b: [0, 0, 1, 0] },
];
const S = 20;
/** All 81 matrices: the first row chooses a column of the picture, the second row a line. */
const spot = ([p, q, r, s]: Matrix) => [(3 * p + q) * S + S / 2 + Math.floor(p) * 8, (3 * r + s) * S + S / 2 + r * 8];
const ALL = Array.from({ length: 81 }, (_, k): Matrix => [Math.floor(k / 27), Math.floor(k / 9) % 3, Math.floor(k / 3) % 3, k % 3]);

function Field({ on, title, first }: { on: Matrix[]; title: string; first?: Matrix[] }) {
  const has = new Set(on.map((m) => m.join()));
  const old = first && new Set(first.map((m) => m.join()));
  return (
    <figure className="field-of">
      <svg viewBox={`0 0 ${9 * S + 16} ${9 * S + 16}`} className="art art--square" role="img" aria-label={`${title}: ${on.length} of 81 matrices`}>
        {ALL.map((m) => {
          const [x, y] = spot(m);
          const key = m.join();
          return <circle key={key} cx={x} cy={y} r={has.has(key) ? 7 : 2.2} className={!has.has(key) ? "hour" : old && !old.has(key) ? "found" : "hour-on"} />;
        })}
      </svg>
      <figcaption>
        {title}: {on.length}
      </figcaption>
    </figure>
  );
}

/** The ring that two matrices make, and what comes back if one commutes twice. */
export default function TwoByTwo() {
  const [{ a, b }, set] = useState<{ a: Matrix; b: Matrix }>(GIVEN[0]);
  const ring = made([a, b], 2);
  const [first, second] = [commuting([a, b], 2), commuting(commuting([a, b], 2), 2)];
  const entry = (which: "a" | "b", m: Matrix) => (
    <div className="entries" role="group" aria-label={`The matrix ${which.toUpperCase()}`} style={{ "--by": 2 } as CSSProperties}>
      {m.map((v, k) => (
        <button key={k} type="button" aria-label={`Row ${Math.floor(k / 2) + 1}, column ${(k % 2) + 1}: ${v}`} onClick={() => set({ a, b, [which]: m.map((u, j) => (j === k ? (u + 1) % 3 : u)) })}>
          {v}
        </button>
      ))}
    </div>
  );
  return (
    <>
      <p>
        Two operators <i>A</i> and <i>B</i> on pairs of numbers modulo 3. Which matrices do they make, with sums, products and multiples of 1?
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a.join() === a.join() && g.b.join() === b.join())} on={(i) => set(GIVEN[i])} label="Matrices to begin with" />
      <div className="pair">
        <span>
          <i>A</i> =
        </span>
        {entry("a", a)}
        <span>
          <i>B</i> =
        </span>
        {entry("b", b)}
      </div>
      <div className="fields">
        <Field title="made by A and B" on={span(ring, 2)} />
        <Field title="commute with both" on={span(first, 2)} />
        <Field title="commute with all of those" on={span(second, 2)} first={span(ring, 2)} />
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.6em" } as CSSProperties}>
        <p className="big">{ring.length === 3 ? "One does not come back." : "One comes back to what A and B have made."}</p>
        <p>
          {ring.length === 3
            ? "The orange matrices are too many. With 27 matrices the ring is, up to a change of basis, the ring of all triangular ones."
            : ring.length === 4
              ? "A and B make all 81 matrices. Only the multiples of 1 commute with them, and everything commutes with those."
              : ring.length === 2
                ? "All nine matrices are a + bX for a single matrix X. So this is a case of the theorem on one operator."
                : "A and B are multiples of 1. Everything commutes with them, and only the multiples of 1 commute with everything."}
        </p>
      </div>
    </>
  );
}
