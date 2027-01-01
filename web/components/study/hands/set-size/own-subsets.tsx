"use client";

import { useState } from "react";
import "./size.css";

const X = ["a", "b", "c", "d", "e"];
const START = ["11000", "00000", "01101", "11111", "10010"].map((r) => [...r].map((c) => c === "1"));
const show = (s: boolean[]) => (s.some(Boolean) ? `{${X.filter((_, i) => s[i]).join(", ")}}` : "the empty set");

/** A set with five elements, a subset attached to each, and the subset that is attached to none. */
export default function OwnSubsets() {
  const [phi, set] = useState(START);
  const [given, give] = useState<{ to: number; was: boolean[] } | null>(null);
  const missing = phi.map((r, i) => !r[i]);
  const flip = (i: number, j: number) => {
    give(null);
    set(phi.map((r, k) => (k === i ? r.map((v, l) => (l === j ? !v : v)) : r)));
  };
  const hand = (i: number) => {
    give({ to: i, was: missing });
    set(phi.map((r, k) => (k === i ? missing : r)));
  };
  return (
    <>
      <p>Each row says which elements belong to the subset attached to the letter in front. Press a place to change it.</p>
      <div className="duo">
        <div className="subsets">
          <div className="subsets__row" aria-hidden="true">
            <span />
            {X.map((x) => (
              <i key={x}>{x}</i>
            ))}
          </div>
          {phi.map((r, i) => (
            <div className="subsets__row" key={i} role="group" aria-label={`The subset attached to ${X[i]}`}>
              <i>{X[i]}</i>
              {r.map((v, j) => (
                <button key={j} type="button" aria-pressed={v} aria-label={`${X[j]} belongs to it`} data-own={i === j || undefined} onClick={() => flip(i, j)} />
              ))}
            </div>
          ))}
          <div className="subsets__row subsets__missing" role="img" aria-label={`The missing set is ${show(missing)}`}>
            <i>D</i>
            {missing.map((v, j) => (
              <span key={j} data-on={v || undefined} />
            ))}
          </div>
        </div>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
            <p className="big">D is {show(missing)}.</p>
            <p>
              {given
                ? `Now ${show(given.was)} is attached to ${X[given.to]}. But ${X[given.to]} ${given.was[given.to] ? "belongs to it, so it has left D" : "does not belong to it, so it has joined D"}. The set that was missing has an owner, and another one is missing.`
                : "It differs from each row at the framed place: a letter belongs to D exactly if it does not belong to its own subset."}
            </p>
          </div>
          <p className="lab">Attach D to</p>
          <div className="choose" role="group" aria-label="Attach D to one of the letters">
            {X.map((x, i) => (
              <button key={x} type="button" onClick={() => hand(i)}>
                {x}
              </button>
            ))}
          </div>
        </div>
      </div>
    </>
  );
}
