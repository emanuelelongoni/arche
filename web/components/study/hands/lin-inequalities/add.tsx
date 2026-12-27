"use client";

import { Fragment } from "react";
import { Choose, Scrub, kept } from "../kit";
import { Planes } from "./planes";
import { add, proves, type Row } from "./rows";
import { Line } from "./said";

const ROWS: Row[] = [
  { a: [1, 2], b: 4 },
  { a: [-1, 1], b: -3 },
  { a: [0, -1], b: -1 },
];
const own = kept({ y: [1, 1, 0] });

/** The three conditions of the opening, and weights for them. */
export default function Add() {
  const { y } = own.use();
  const s = add(ROWS, y);
  const done = proves(ROWS, y);
  const none = y.every((v) => v === 0);
  const empty = s.a.every((v) => v === 0);
  return (
    <>
      <p>Choose how often each inequality is taken. The orange line in the drawing is the border of the sum.</p>
      <Choose names={["the first two", "all once", "only the third"]} at={[[1, 1, 0], [1, 1, 1], [0, 0, 1]].findIndex((g) => g.join() === y.join())} on={(i) => own.set({ y: [[1, 1, 0], [1, 1, 1], [0, 0, 1]][i] })} label="Weights to begin with" />
      <div className="duo">
        <Planes rows={ROWS} sum={empty ? undefined : s} label="Three half planes without a common point, and the border of their sum" />
        <div>
          <div className="heavy" role="group" aria-label="The inequalities with their weights">
            {ROWS.map((r, i) => (
              <Fragment key={i}>
                <Scrub value={y[i]} min={0} max={9} px={20} label={`Weight of inequality ${i + 1}`} on={(v) => own.set({ y: y.map((o, j) => (j === i ? v : o)) })} />
                <span>times</span>
                <span>
                  <Line r={r} />
                </span>
              </Fragment>
            ))}
            <hr />
            <span>sum</span>
            <span />
            <b>
              <Line r={s} />
            </b>
          </div>
          <div aria-live="polite" style={{ minHeight: "5.5em" }}>
            <p>
              {none
                ? "With no weight at all the sum says 0 ≤ 0."
                : done
                  ? "This is false. So the three conditions have no common solution."
                  : `This is true for every point that satisfies the inequalities you have taken${y.every((v) => v > 0) ? ", if there were one" : ""}. There is still an unknown in it, so it is no contradiction.`}
            </p>
          </div>
        </div>
      </div>
    </>
  );
}
