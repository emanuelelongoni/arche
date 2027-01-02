"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { partner } from "./words";
import { ONE, RIDDLES, found, letter, seat, times, value, type M } from "./shears";
import { Word } from "./word";
import "./free.css";

const LONG = 14;
const minus = (n: number) => String(n).replace("-", "−");

/** A matrix is a hidden word. The reader undoes it letter by letter, and its first column jumps between two parts of the plane. */
export default function Jump() {
  const [n, go] = useState(0);
  const [done, put] = useState("");
  const one = n === RIDDLES.length;
  const m = one ? 1 : 2;
  const start = one ? ONE : value(RIDDLES[n], m);
  const all = [...done].reduce<M[]>((l, c) => [times(letter(c, m), l[0]), ...l], [start]);
  const now = all[0];
  const spots = all.map(([p, , r]) => seat([p, r])).reverse();
  const home = String(now) === String(ONE);
  const [x, y] = [Math.abs(now[0]), Math.abs(now[2])];
  const word = found([...done].reverse().join(""));
  const back = done.length > 0 && partner(done.at(-1)!);
  return (
    <>
      <Choose names={[...RIDDLES.map((_, i) => `Riddle ${i + 1}`), "With 1 in place of 2"]} at={n} on={(i) => (go(i), put(""))} label="Which matrix" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square twoparts" role="img" aria-label={`The plane with the two parts A and B, which leave out the two diagonals. The first column is (${now[0]}, ${now[2]})`}>
          <path className="twoparts__a" d="M150 150L6 6L6 294ZM150 150L294 6L294 294Z" />
          <text x={24} y={155}>
            A
          </text>
          <text x={150} y={26}>
            B
          </text>
          <path className="twoparts__way" d={`M${spots.map((s) => s.map((c) => c.toFixed(1)).join(" ")).join("L")}`} />
          {spots.map(([u, v], i) => (
            <circle key={i} className={i === spots.length - 1 ? "twoparts__now" : "twoparts__was"} cx={u} cy={v} r={i === spots.length - 1 ? 8 : 4} />
          ))}
        </svg>
        <div>
          <table className="twoparts__matrix" aria-label="The matrix now">
            <tbody>
              <tr>
                <td>{minus(now[0])}</td>
                <td>{minus(now[1])}</td>
              </tr>
              <tr>
                <td>{minus(now[2])}</td>
                <td>{minus(now[3])}</td>
              </tr>
            </tbody>
          </table>
          <div className="choose" role="group" aria-label="Multiply from the left">
            {[..."aAbB"].map((c) => (
              <button key={c} type="button" disabled={done.length >= LONG} onClick={() => put(done + c)}>
                <Word w={c} />
              </button>
            ))}
            <button type="button" disabled={!done} onClick={() => put(done.slice(0, -1))}>
              One step back
            </button>
            <button type="button" onClick={() => put("")}>
              Begin again
            </button>
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
            {home && !one ? (
              <p>
                This is the identity. So the hidden word was <Word w={word} />.
              </p>
            ) : home && done && one ? (
              word ? (
                <p>
                  This is the identity again, after the word <Word w={[...done].reverse().join("")} powers />. So these two matrices obey a relation.
                </p>
              ) : (
                <p>You have only undone your own steps.</p>
              )
            ) : one ? (
              <p>Multiply until the identity comes back, but do not simply undo your steps. The first column is ({minus(now[0])}, {minus(now[2])}). {x > y ? "It is in A." : x < y ? "It is in B." : "It is on the border between A and B."}</p>
            ) : y === 0 ? (
              <p>The first column is ({minus(now[0])}, 0). Now look at the second one.</p>
            ) : (
              <p>
                Bring the matrix to the identity, letter by letter. The first column is ({minus(now[0])}, {minus(now[2])}). {x > y ? "The upper entry is larger in size, so it is in A." : "The lower entry is larger in size, so it is in B."}
              </p>
            )}
            {done && (
              <p>
                You have multiplied by <Word w={[...done].reverse().join("")} />.{back && !home && !one && done.length > 7 ? " If an entry grows in absolute value, you are moving away from the identity." : ""}
              </p>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
