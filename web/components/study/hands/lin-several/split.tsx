"use client";

import { Fragment } from "react";
import { Choose, Mixed, Scrub, kept } from "../kit";
import { SIGNS, parts } from "./signs";
import "./several.css";

const GIVEN = [
  { name: "one place", w: [4, 0, 0, 0] },
  { name: "all different", w: [7, 3, 1, 5] },
  { name: "the first half", w: [4, 4, 0, 0] },
];
const own = kept({ w: GIVEN[1].w });
const n1 = (x: number) => +x.toFixed(1);
const NAMES = ["P = 1, Q = 1", "P = −1, Q = 1", "P = 1, Q = −1", "P = −1, Q = −1"];

/** A vector of the reader's own as four bars, and the four parts of which it is the sum. */
export default function Split() {
  const { w } = own.use();
  const four = parts(w);
  const H = 5.2;
  const bars = (x: number, v: number[]) =>
    v.map((h, i) => <rect key={i} x={x + i * 25} y={n1(h > 0 ? 70 - h * H : 70)} width={19} height={Math.max(1, n1(Math.abs(h) * H))} data-minus={h < 0 || undefined} />);
  return (
    <div className="splits">
      <p>
        Your vector: ({w.map((x, i) => (
          <Fragment key={i}>
            {i > 0 && ", "}
            <Scrub value={x} min={-9} max={9} label={`Coordinate ${i + 1}`} on={(v) => own.set({ w: w.map((o, j) => (j === i ? v : o)) })} />
          </Fragment>
        ))})
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.w.join() === w.join())} on={(i) => own.set({ w: GIVEN[i].w })} label="A vector to begin with" />
      <div className="splits__row">
        <figure className="splits__own">
          <svg viewBox="0 0 110 140" role="img" aria-label={`The vector ${w.join(", ")}`}>
            <path className="axis" d="M2 70H108" />
            {bars(8, w)}
          </svg>
          <figcaption>your vector</figcaption>
        </figure>
        {SIGNS.map((s, k) => (
          <figure key={k}>
            <svg viewBox="0 0 110 140" role="img" aria-label={`The part for ${NAMES[k]}`}>
              <path className="axis" d="M2 70H108" />
              {bars(8, s.map((x) => (x * four[k]) / 4))}
            </svg>
            <figcaption>
              <b>
                <Mixed v={four[k] / 4} />
              </b>{" "}
              · ({s.map((x) => (x < 0 ? "−1" : "1")).join(", ")})
            </figcaption>
          </figure>
        ))}
      </div>
      <p aria-live="polite">
        {four.every((x) => x === 0) ? "The vector 0 has only parts that are 0." : `${["", "One part is", "Two parts are", "Three parts are", "All four parts are"][four.filter((x) => x !== 0).length]} not 0, and each of them is an eigenvector of P and of Q.`}
      </p>
    </div>
  );
}
