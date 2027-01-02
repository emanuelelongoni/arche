"use client";

import { Scrub, kept } from "../kit";
import { together } from "./flats";
import "./plane.css";
import "../nt-division/division.css";

const own = kept({ n: 5, d: 3, e: 2 });
const WORD = ["a point", "a line", "a plane"];
const flat = (k: number) => WORD[k] ?? `a flat of dimension ${k}`;

/** All that two flats of given dimensions can do in a space of a given dimension. */
export default function FlatTable() {
  const { n, d, e } = own.use();
  const rows = together(n, d, e);
  const free = rows.some((r) => r.miss !== null);
  const point = rows[0].k === 0;
  return (
    <>
      <p>
        The space has the dimension <Scrub value={n} min={1} max={7} px={26} label="The dimension of the space" on={(n) => own.set({ n, d: Math.min(d, n), e: Math.min(e, n) })} />. Take a flat of dimension <Scrub value={d} min={0} max={n} px={26} label="The dimension of the first flat" on={(d) => own.set({ d })} /> and one of dimension <Scrub value={e} min={0} max={n} px={26} label="The dimension of the second flat" on={(e) => own.set({ e })} />. What can they do?
      </p>
      <div className="duo">
        <div className="geo-rows nt-keep" style={{ "--keep": "18em" } as React.CSSProperties}>
          {rows.map((r) => (
            <div key={r.k}>
              <b>{r.k ? `They share ${r.k === 1 ? "one direction" : `the directions of ${flat(r.k)}`}.` : "They share no direction."}</b>
              <br />
              They meet in {flat(r.k)}, and the join has the dimension {r.meet}.{" "}
              {r.miss === null ? "They cannot miss each other." : `Or they miss, and it has the dimension ${r.miss}.`}
            </div>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{point ? "A single common point is possible." : `If they meet, they have at least ${flat(rows[0].k)} in common.`}</p>
          <p>{point ? `The two dimensions add up to ${d + e}, and this is not more than ${n}.` : `The two dimensions add up to ${d + e}. This is ${d + e - n} more than the space has.`}</p>
          <p>
            {!free
              ? "One of the two is the whole space. So they always meet."
              : rows[0].miss === null
                ? `They can also miss each other, but only if they share more directions than they must: at least ${rows.find((r) => r.miss !== null)!.k === 1 ? "one" : `those of ${flat(rows.find((r) => r.miss !== null)!.k)}`}.`
                : "They can also miss each other, even without a common direction."}
          </p>
        </div>
      </div>
    </>
  );
}
