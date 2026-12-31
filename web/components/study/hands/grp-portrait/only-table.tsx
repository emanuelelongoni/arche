"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { all, conjugate, inverse, RECTANGLE, table } from "./motions";
import "./portrait.css";

const LETTERS = "pqruvw";
const GROUPS = [table(all(3), 3), RECTANGLE];
// Which element has which letter. The first list gives the table in the text.
const NAMES = [
  [[3, 1, 0, 4, 2, 5], [1, 2, 0, 3]],
  [[2, 5, 4, 0, 3, 1], [3, 0, 2, 1]],
  [[5, 0, 2, 3, 4, 1], [2, 3, 1, 0]],
];
// all sides are equal, so that every exchange of two corners is a mirror of the triangle that is drawn
const AT = [[150, 206 - 100 * Math.sqrt(3)], [250, 206], [50, 206]];

/** Nothing but a table with invented names. The reader picks an element and sees what it does to the elements of order two. */
export default function OnlyTable() {
  const [which, take] = useState(0);
  const [names, rename] = useState(0);
  const [g, pick] = useState(1);
  const t = GROUPS[which];
  // place[k] is the letter of element k; order lists the elements by their letters
  const letter = NAMES[names][which];
  const order = letter.map((_, i) => letter.indexOf(i));
  const say = (k: number) => LETTERS[letter[k]];
  const at = Math.min(g, t.length - 1);
  const threes = order.filter((k) => k !== 0 && t[k][k] === 0);
  const to = threes.map((k) => threes.indexOf(conjugate(t, at, k)));
  const moved = to.filter((j, i) => i !== j).length;
  return (
    <>
      <Choose names={["Triangle", "Rectangle"]} at={which} on={(i) => (take(i), pick(1))} label="Whose table" />
      <div className="duo">
        <div>
          <table className="names">
            <thead>
              <tr>
                <td />
                {order.map((k) => (
                  <th key={k} scope="col">
                    {say(k)}
                  </th>
                ))}
              </tr>
            </thead>
            <tbody>
              {order.map((r) => (
                <tr key={r} data-now={r === at || undefined}>
                  <th scope="row">
                    <button type="button" aria-pressed={r === at} aria-label={`Take ${say(r)}`} onClick={() => pick(r)}>
                      {say(r)}
                    </button>
                  </th>
                  {order.map((c) => (
                    <td key={c}>{say(t[r][c])}</td>
                  ))}
                </tr>
              ))}
            </tbody>
          </table>
          <p className="hands__acts">
            <button type="button" className="btn" onClick={() => rename((names + 1) % NAMES.length)}>
              Other names
            </button>
          </p>
        </div>
        <div>
          <svg viewBox="0 0 300 240" className="art portrait" role="img" aria-label={`Taking ${say(at)}: ${threes.map((k, i) => `${say(k)} goes to ${say(threes[to[i]])}`).join(", ")}`}>
            <path d={`M${AT.map((p) => p.join(" ")).join("L")}Z`} className="side" />
            {to.map((j, i) => {
              if (i === j) return null;
              const [a, b] = [AT[i], AT[j]];
              const [mx, my] = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2];
              const l = Math.hypot(b[0] - a[0], b[1] - a[1]);
              const [nx, ny] = [(b[1] - a[1]) / l, (a[0] - b[0]) / l];
              const [cx, cy] = [mx + 26 * nx, my + 26 * ny];
              const [dx, dy] = [(b[0] - cx) / Math.hypot(b[0] - cx, b[1] - cy), (b[1] - cy) / Math.hypot(b[0] - cx, b[1] - cy)];
              const [ex, ey] = [b[0] - 24 * dx, b[1] - 24 * dy];
              return (
                <g key={i}>
                  <path d={`M${a[0]} ${a[1]}Q${cx} ${cy} ${ex} ${ey}`} className="way" />
                  <path d={`M${ex} ${ey}l${-10 * dx - 5 * dy} ${-10 * dy + 5 * dx}l${10 * dy} ${-10 * dx}Z`} className="way__tip" />
                </g>
              );
            })}
            {threes.map((k, i) => (
              <g key={k}>
                <circle cx={AT[i][0]} cy={AT[i][1]} r={20} className="corner" />
                <text x={AT[i][0]} y={AT[i][1] + 7}>
                  {say(k)}
                </text>
              </g>
            ))}
          </svg>
          <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
            <p>
              The three elements of order two are <b>{threes.map(say).join(", ")}</b>. Take the element <b>{say(at)}</b>, whose inverse is {say(inverse(t, at))}.
            </p>
            <p>{threes.map((k, i) => `${say(at)}${say(k)}${say(inverse(t, at))} = ${say(threes[to[i]])}`).join(", ")}.</p>
            <p>{at === 0 ? "This is the identity. Nothing moves." : moved === 0 ? "Nothing moves, and it is the same for each of the four elements. So conjugation does not move these three as the corners of a triangle move." : moved === 2 ? "One corner stays and two change places: a mirror." : "All three go round: a turn."}</p>
          </div>
        </div>
      </div>
    </>
  );
}
