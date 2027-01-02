"use client";

import { Fragment, useState } from "react";
import { Choose, Scrub } from "../kit";
import { and } from "../lin-shared/parts";
import { chains, drops, grows, pulled } from "./chains";
import "./ranks.css";

const GIVEN = [
  { name: "a first try", r: [6, 4, 3, 1, 0] },
  { name: "slowly", r: [5, 3, 2, 1, 0] },
  { name: "something stays", r: [5, 3, 2, 2, 2] },
  { name: "nothing is lost", r: [4, 4, 4, 4, 4] },
];
const Power = ({ k }: { k: number }) =>
  k ? (
    <span>
      <i>A</i>
      {k > 1 && <sup>{k}</sup>}
    </span>
  ) : (
    <i>I</i>
  );
const dimensions = (n: number) => `${n} ${n === 1 ? "dimension" : "dimensions"}`;

/** Ranks of the reader's own for I, A, A², A³ and A⁴: a matrix that has them, or the step in which too much is lost. */
export default function OwnRanks() {
  const [r, set] = useState(GIVEN[0].r);
  const d = drops(r);
  const bad = grows(r);
  const { lengths, kept } = chains(r);
  const starts = lengths.map((_, j) => lengths.slice(0, j).reduce((s, l) => s + l, 1));
  const lost = r[0] - kept;
  const still = d.findIndex((x) => !x);
  const e = (i: number) => (
    <>
      <i>e</i>
      <sub>{i}</sub>
    </>
  );
  return (
    <>
      <p>Choose the ranks yourself: pull at the numbers. Hollow is what the next step kills. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.r.join() === r.join())} on={(i) => set(GIVEN[i].r)} label="Ranks to begin with" />
      <div className="duo duo--even">
        <div className="ranks">
          {r.map((n, k) => (
            <div key={k} data-bad={(bad >= 0 && k === bad) || undefined}>
              <span className="ranks__dots" aria-hidden="true">
                {Array.from({ length: n }, (_, i) => (
                  <span key={i} data-killed={i >= (r[k + 1] ?? n) || undefined} />
                ))}
              </span>
              <Scrub value={n} min={k ? 0 : 1} max={6} px={24} label={k ? `Rank of A to the power ${k}` : "Rank of I, the number of rows"} on={(to) => set(pulled(r, k, to))} />
              <Power k={k} />
            </div>
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {bad >= 0 ? (
            <>
              <p className="big">No matrix has these ranks.</p>
              <p>
                In the image of <Power k={bad - 1} /> the map kills {d[bad - 1] ? dimensions(d[bad - 1]) : "nothing"}. The image of <Power k={bad} /> lies inside it, and there {dimensions(d[bad])} would have to go.
              </p>
            </>
          ) : (
            <>
              <p className="big">There is such a matrix.</p>
              <p>
                {lost > 0 && (
                  <>
                    Let <i>A</i> send{" "}
                    {and(
                      lengths.map((l, j) => (
                        <span key={j} className="ranks__chain">
                          {Array.from({ length: l }, (_, i) => (
                            <Fragment key={i}>{e(starts[j] + i)} ↦ </Fragment>
                          ))}
                          0
                        </span>
                      )),
                    )}
                    .{" "}
                  </>
                )}
                {kept > 0 && (
                  <>
                    {lost ? "It leaves " : "Take the identity matrix: it leaves "}
                    {and(Array.from({ length: kept }, (_, i) => <Fragment key={i}>{e(lost + 1 + i)}</Fragment>))} where {kept === 1 ? "it is" : "they are"}.
                  </>
                )}
              </p>
              <p>
                {still === 0
                  ? "The first step loses nothing, so no later one does."
                  : still > 0
                    ? "Once a step loses nothing, nothing is lost any more."
                    : `The steps lose ${d.join(", ")}. This never grows.`}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
