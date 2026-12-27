"use client";

import { Scrub, kept } from "../kit";
import { gcd, upTo } from "../grp-foundations/groups";
import { cell, lcm } from "../grp-foundations/integers";
import { Places } from "../grp-foundations/rows";

const own = kept({ m: 6, n: 8, k: 1 });

/** The cosets of H ∩ K sorted by the cosets of H and of K, for H the multiples of m and K those of n. */
export default function OwnIndex() {
  const { m, n, k } = own.use();
  const [L, d] = [lcm(m, n), gcd(m, n)];
  const at = (r: number, c: number) => cell(n, m, r, c)[0];
  return (
    <>
      <p>
        In ℤ let <i>H</i> be the multiples of <Scrub value={m} min={1} max={8} label="The index of H" on={(v) => own.set({ m: v, k: k % lcm(v, n) })} /> and <i>K</i> those of <Scrub value={n} min={1} max={8} label="The index of K" on={(v) => own.set({ n: v, k: k % lcm(m, v) })} />. A column is a coset of <i>H</i>, a row a coset of <i>K</i>. Touch a place.
      </p>
      <div className="duo">
        <Places cols={upTo(m).map(String)} rows={upTo(n).map(String)} corner="" now={[k % n, k % m]} pick={(r, c) => at(r, c) !== undefined && own.set({ k: at(r, c) })} look={(r, c) => (at(r, c) === undefined ? "none" : r === k % n && c === k % m ? "on" : undefined)} label="The cosets of the intersection">
          {(r, c) => `${at(r, c) ?? ""}`}
        </Places>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          <p className="big">
            The intersection has index {L}. There {m * n === 1 ? "is one place" : `are ${m * n} places`}.
          </p>
          <p>
            {d === 1 ? "Every place is taken, and the bound is reached." : `${m * n - L} places are empty. A place is taken only if the numbers of its column and its row leave the same remainder modulo ${d}. The multiples of ${d} are the join.`}
          </p>
          <p>
            The coset of {k} goes to the place with column {k % m} and row {k % n}. {k + L} goes there too, but it is in the same coset of the intersection.
          </p>
        </div>
      </div>
    </>
  );
}
