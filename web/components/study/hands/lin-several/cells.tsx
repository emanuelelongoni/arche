"use client";

import { Choose, Scrub, kept } from "../kit";
import { dimension, most, quarrels, type Place } from "./units";
import "./cells.css";

const own = kept<{ n: number; on: Place[] }>({ n: 4, on: [[0, 1], [0, 2]] });
const key = (p: Place) => p.join();

/** A game with places in a square: choose as many as possible so that the matrices with a 1 there commute. */
export default function Cells() {
  const { n, on } = own.use();
  const bad = quarrels(on);
  const hurt = new Set(bad.flat().map(key));
  const has = new Set(on.map(key));
  const size = dimension(on, n);
  const diagonal: Place[] = Array.from({ length: n }, (_, i) => [i, i]);
  const given = [
    { name: "nothing", on: [] as Place[] },
    { name: "the diagonal", on: diagonal },
  ];
  const E = ([i, j]: Place) => (
    <>
      <i>E</i>
      <sub>
        {i + 1}
        {j + 1}
      </sub>
    </>
  );
  const first = bad[0];
  const [a, b] = first ? (first[0][1] === first[1][0] ? first : [first[1], first[0]]) : [];
  return (
    <>
      <p>
        Matrices with <Scrub value={n} min={2} max={6} px={26} label="Number of rows" on={(v) => own.set({ n: v, on: on.filter(([i, j]) => i < v && j < v) })} /> rows. Press the places you want to take.
      </p>
      <Choose names={given.map((g) => g.name)} at={given.findIndex((g) => g.on.length === on.length && g.on.every((p) => has.has(key(p))))} on={(i) => own.set({ on: given[i].on })} label="Places to begin with" />
      <div className="duo">
        <div className="cells" role="group" aria-label="The places of the matrix" style={{ gridTemplateColumns: `repeat(${n}, 44px)` }}>
          {Array.from({ length: n * n }, (_, t) => {
            const p: Place = [Math.floor(t / n), t % n];
            const k = key(p);
            return (
              <button key={k} type="button" aria-pressed={has.has(k)} data-bad={hurt.has(k) || undefined} aria-label={`Row ${p[0] + 1}, column ${p[1] + 1}`} onClick={() => own.set({ on: has.has(k) ? on.filter((q) => key(q) !== k) : [...on, p] })}>
                {has.has(k) ? 1 : 0}
              </button>
            );
          })}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
          <p className="big">{bad.length ? "Not all of them commute" : `${size} independent matrices, all commute`}</p>
          {a && b ? (
            <p>
              {E(a)}
              {E(b)} = {E([a[0], b[1]])}, but {E(b)}
              {E(a)} = {b[1] === a[0] ? E([b[0], a[1]]) : "0"}.
            </p>
          ) : (
            <p>
              {on.length === 0
                ? "Only the identity so far."
                : size === most(n)
                  ? `This is ${size > n ? "more than the diagonal gives" : "as many as the diagonal gives"}, and there is no larger family, of whatever kind.`
                  : size === n && on.length === n
                    ? "The identity is already a sum of these, so it does not count again."
                    : "The identity is counted too."}
            </p>
          )}
        </div>
      </div>
    </>
  );
}
