"use client";

import { Fragment } from "react";
import { Choose, Scrub, kept, signed } from "../kit";
import { SIGNS, factor, image, letter } from "./signs";
import "./several.css";

const VECTORS = [...SIGNS, [1, 1, 0, 0]];
const own = kept({ n: [2, 5, -1, 3], at: 1 });

/** The reader's own four numbers in the square, and what the matrix does to a vector. */
export default function Four() {
  const { n, at } = own.use();
  const v = VECTORS[at];
  const w = image(n, v);
  const k = factor(n, v);
  const list = (x: number[]) => `(${x.map(signed).join(", ")})`;
  return (
    <>
      <p>
        Your four numbers:{" "}
        {["a", "b", "c", "d"].map((l, i) => (
          <Fragment key={l}>
            {i > 0 && ", "}
            <i>{l}</i> = <Scrub value={n[i]} min={-9} max={9} label={`The number ${l}`} on={(x) => own.set({ n: n.map((o, j) => (j === i ? x : o)) })} />
          </Fragment>
        ))}
      </p>
      <Choose names={VECTORS.map(list)} at={at} on={(i) => own.set({ at: i })} label="A vector" />
      <div className="square4" role="img" aria-label={`The matrix sends ${list(v)} to ${list(w)}`}>
        {[0, 1, 2, 3].map((i) => (
          <Fragment key={i}>
            {[0, 1, 2, 3].map((j) => (
              <span key={j} data-l={letter(i, j)}>
                {signed(n[letter(i, j)])}
              </span>
            ))}
            <span>{i === 1 ? "·" : ""}</span>
            <span>{signed(v[i])}</span>
            <span>{i === 1 ? "=" : ""}</span>
            <b>{signed(w[i])}</b>
          </Fragment>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "4.5em" } as React.CSSProperties}>
        <p className="big">
          {k === null ? "Not a multiple" : `${signed(k)} times ${list(v)}`}
        </p>
        <p>
          {at < 4
            ? k === 0
              ? "The matrix sends the vector to 0. This too is an eigenvector, for the eigenvalue 0."
              : "Whatever the numbers are, the vector is only multiplied."
            : k === null
              ? "This vector is an eigenvector only for special numbers."
              : "It is an eigenvector here because c + d = 0. Change c."}
        </p>
      </div>
    </>
  );
}
