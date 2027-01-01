"use client";

import { Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { overlay } from "./decks";
import "./projective.css";

const own = kept({ n: 5, m: 1, k: 3 });

/** The tables of mx + y and m′x + y modulo n, laid on each other: whether they are Latin squares, and which pairs occur. */
export default function TwoTables() {
  const s = own.use();
  const [m, k] = [clamp(s.m, 1, s.n - 1), clamp(s.k, 1, s.n - 1)];
  const n = s.n;
  const o = overlay(n, m, k);
  const bad = [m, k].filter((_, i) => !o.latin[i]);
  const zeros = o.a.flatMap((r, x) => r.map((v, y) => v === 0 && o.b[x][y] === 0)).filter(Boolean).length;
  return (
    <>
      <p>
        Calculate with remainders modulo <Scrub value={n} min={3} max={9} px={24} label="The number n" on={(n) => own.set({ n })} />. In the row <i>x</i> and the column <i>y</i> stand the remainders of <Scrub value={m} min={1} max={n - 1} px={22} label="The factor of the first table" on={(m) => own.set({ m })} /> <i>x</i> + <i>y</i> and, in orange, of <Scrub value={k} min={1} max={n - 1} px={22} label="The factor of the second table" on={(k) => own.set({ k })} /> <i>x</i> + <i>y</i>.
      </p>
      <div className="duo">
        <div className="geo-latin" style={{ gridTemplateColumns: `repeat(${n}, minmax(0, 1fr))`, fontSize: n > 7 ? "0.82em" : undefined }} role="img" aria-label={`Two tables modulo ${n}, laid on each other`}>
          {o.a.flatMap((r, x) =>
            r.map((v, y) => (
              <span key={`${x} ${y}`} data-on={(v === 0 && o.b[x][y] === 0) || undefined}>
                {v}
                <i>{o.b[x][y]}</i>
              </span>
            )),
          )}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">{bad.length ? "Not two Latin squares." : m === k ? "Twice the same table." : o.all ? "The squares are orthogonal." : "Latin squares, but not orthogonal."}</p>
          <p>
            {o.pairs} of the {n * n} pairs occur. The pair 0, 0 stands in {zeros === 1 ? "one place" : `${zeros} places`}, shown in green.
          </p>
          <p>
            {bad.length
              ? `In the table with the factor ${bad[0]} a column repeats its numbers, because ${bad[0]} and ${n} have a common divisor.`
              : m === k
                ? "Choose two different factors."
                : o.all
                  ? "So a card of the one class and a card of the other have exactly one place in common."
                  : `The difference ${Math.abs(m - k)} of the factors has a common divisor with ${n}.`}
            {n === 6 && " Modulo 6 only the factors 1 and 5 give Latin squares."}
          </p>
        </div>
      </div>
    </>
  );
}
