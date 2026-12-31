"use client";

import { useState } from "react";
import { nameQuaternion, nameSquare, quaternions, read, square, test, type Pair } from "./laws";
import "../grp-solvable/solvable.css";
import "./corners.css";

const TRY = ["x^2 = e", "x^4 = e", "x^2 y = y x^2", "(x y)^2 = x^2 y^2", "x y x' y' = y x y' x'", "x^2 y^2 = (x y)^2 x^2"];

/** A law of one's own, tried in the two groups with eight elements. */
export default function TwoGroups() {
  const [text, set] = useState(TRY[0]);
  const law = read(text, false);
  const row = (title: string, world: typeof square, name: (p: Pair) => string) => {
    if (typeof law === "string") return null;
    const { good, of, bad } = test(law, world);
    return (
      <tr>
        <th scope="row">{title}</th>
        <td>
          <b>{bad ? "fails" : "holds"}</b>
        </td>
        <td>
          {good} of {of}
        </td>
        <td>{bad && law.letters.length ? law.letters.map((l) => `${l} = ${name(bad[l])}`).join(", ") : "–"}</td>
      </tr>
    );
  };
  return (
    <>
      <label className="ac-law">
        <span>Your law</span>
        <input value={text} maxLength={60} autoComplete="off" autoCapitalize="none" spellCheck={false} onChange={(e) => set(e.target.value)} />
      </label>
      <p>
        Letters <i>x</i>, <i>y</i>, <i>z</i>, the neutral element <i>e</i>, products like x y or x·y, powers like x^3 with at most three digits, and x&apos; for the inverse.
      </p>
      <div className="gs-list" role="group" aria-label="Laws to begin with">
        {TRY.map((t) => (
          <button key={t} type="button" aria-pressed={t === text} onClick={() => set(t)}>
            {t}
          </button>
        ))}
      </div>
      <div aria-live="polite">
        {typeof law === "string" ? (
          <p>{law}</p>
        ) : (
          <>
            <table className="ac-table">
              <thead>
                <tr>
                  <th scope="col">group</th>
                  <th scope="col">law</th>
                  <th scope="col">true for</th>
                  <th scope="col">not for</th>
                </tr>
              </thead>
              <tbody>
                {row("square", square, nameSquare)}
                {row("quaternions", quaternions, nameQuaternion)}
              </tbody>
            </table>
            <p>The numbers may differ. That one of them is full and the other is not will never happen.</p>
          </>
        )}
      </div>
    </>
  );
}
