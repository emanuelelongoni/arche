"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import "../alg-shared/small.css";

const WORDS = [
  ["none", "some"],
  ["none", "one", "many"],
  ["none", "one", "two", "many"],
];

/** Two flocks x and y are joined by equal flocks z. We compare numbers, and the shepherd compares his words. */
export default function Shepherd() {
  const [k, setK] = useState(0);
  const [t, setT] = useState([0, 5, 2]);
  const [x, y, z] = t;
  const say = (n: number) => WORDS[k][Math.min(n, k + 1)];
  const n = (i: number, name: string) => <Scrub value={t[i]} min={0} max={9} label={name} on={(v) => setT(t.map((o, j) => (i === j ? v : o)))} />;
  const same = say(x + z) === say(y + z);
  const wrong = same && say(x) !== say(y);
  return (
    <>
      <p>
        One flock has {n(0, "The first flock")} sheep, the other {n(1, "The second flock")}. Each is joined by {n(2, "What joins each flock")} more. How many words has the shepherd for the size of a flock?
      </p>
      <Choose names={WORDS.map((w) => w.join(", "))} at={k} on={setK} label="The words of the shepherd" />
      <div className="duo duo--even">
        <table className="cellgrid">
          <thead>
            <tr>
              <th />
              <th>we</th>
              <th>the shepherd</th>
            </tr>
          </thead>
          <tbody>
            {[
              ["before", x, y],
              ["after", x + z, y + z],
            ].map(([when, p, q]) => (
              <tr key={when}>
                <th scope="row">{when}</th>
                <td>
                  <span className="cell">
                    {p}, {q}
                  </span>
                </td>
                <td>
                  <span className="cell" data-other={(when === "before" && wrong) || undefined}>
                    {say(p as number)}, {say(q as number)}
                  </span>
                </td>
              </tr>
            ))}
          </tbody>
        </table>
        <div className="duo__say" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
          <p className="big">{wrong ? "He concludes, and he is wrong." : same ? "He concludes, and he is right." : "He concludes nothing, and he is right."}</p>
          <p>
            {wrong
              ? `Afterwards both flocks are “${say(x + z)}” for him. So he thinks that they were equal before. But “${say(x)}” is not “${say(y)}”.`
              : same
                ? x === y
                  ? "The flocks were equal before, and they are equal now."
                  : `Afterwards both are “${say(x + z)}”, and before both were “${say(x)}”. That ${x} is not ${y} he has never seen.`
                : `Afterwards the flocks are “${say(x + z)}” and “${say(y + z)}” for him. The rule begins with “if they are equal”, and they are not.`}
          </p>
          {wrong && <p>{k < 2 ? "One more word may help him here. But if enough sheep join, he is wrong again." : "Whatever the number of his words: if enough sheep join, the last one covers both."}</p>}
        </div>
      </div>
    </>
  );
}
