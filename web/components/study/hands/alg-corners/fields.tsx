"use client";

import { useState } from "react";
import { field, pairs, read, test, type Pair, type World } from "./laws";
import "../grp-solvable/solvable.css";
import "./corners.css";

const TRY = ["x x' x = x", "(x y)' = x' y'", "x (y + z) = x y + x z", "x x' = 1", "x^6 = x^2"];
const F = [2, 3, 5].map((p) => ({ name: `field with ${p} elements`, world: field(p) }));
const PAIRS = pairs(2, 3);
const pair = ([a, b]: Pair) => `(${a}, ${b})`;

/** A law of one's own, tried in three fields and in the pairs. */
export default function Fields() {
  const [text, set] = useState(TRY[0]);
  const law = read(text, true);
  const line = <T,>(w: World<T>, show: (v: T) => string) => {
    if (typeof law === "string") return null;
    const { bad } = test(law, w);
    return bad ? `fails${law.letters.length ? ` for ${law.letters.map((l) => `${l} = ${show(bad[l])}`).join(", ")}` : ""}` : "holds";
  };
  const three = F.map((f) => line(f.world, String));
  const both = line(PAIRS, pair);
  return (
    <>
      <label className="ac-law">
        <span>Your law</span>
        <input value={text} maxLength={60} autoComplete="off" autoCapitalize="none" spellCheck={false} onChange={(e) => set(e.target.value)} />
      </label>
      <p>
        Letters <i>x</i>, <i>y</i>, <i>z</i>, whole numbers with at most three digits, + and −, products like x y or x·y, powers like x^3, and x&apos; for the inverse, with 0&apos; = 0.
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
              <tbody>
                {F.map((f, i) => (
                  <tr key={f.name}>
                    <th scope="row">{f.name}</th>
                    <td>{three[i]}</td>
                  </tr>
                ))}
                <tr>
                  <th scope="row">
                    <b>the 6 pairs</b>
                  </th>
                  <td>
                    <b>{both}</b>
                  </td>
                </tr>
              </tbody>
            </table>
            <p className="big">
              {both !== "holds" ? "It is no law of all fields." : three[2] === "holds" ? "It does not keep the pairs out." : "It holds for the pairs, but not in all fields."}
            </p>
            <p>{both !== "holds" ? "It fails already in the field with 2 or with 3 elements." : "It holds in the fields with 2 and with 3 elements, so it holds in each place of a pair. And still (1, 0) · (0, 1) = (0, 0)."}</p>
          </>
        )}
      </div>
    </>
  );
}
