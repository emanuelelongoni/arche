"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { commutator, conj, cycles, perm, show, type Perm } from "./perm";
import "./renaming.css";

const FROM: { name: string; x: Perm }[] = [
  { name: "Four pairs", x: perm(8, [0, 1], [2, 3], [4, 5], [6, 7]) },
  { name: "A circle of seven", x: perm(8, [0, 1, 2, 3, 4, 5, 6]) },
  { name: "Two circles of four", x: perm(8, [0, 1, 2, 3], [4, 5, 6, 7]) },
  { name: "Only four places", x: perm(4, [0, 1], [2, 3]) },
];
const START = [0, 1, 2];
const NUMBER = ["no", "one", "two", "three", "four", "five", "six", "seven", "eight"];

/** The arcs of a permutation over (or under) a row of points. An exchange is one arc without a head. */
function Arcs({ p, at, y, up, pale }: { p: Perm; at: (i: number) => number; y: number; up: boolean; pale: (i: number) => boolean }) {
  return (
    <>
      {p.map((j, i) => {
        if (i === j || (p[j] === i && j < i)) return null;
        const s = up ? -1 : 1;
        const back = j < i;
        const h = 20 + Math.abs(at(i) - at(j)) * (back ? 0.36 : 0.3);
        const [a, b, r] = [at(i), at(j), y + s * 15];
        const [cx, cy] = [(a + b) / 2, r + s * h * 1.6];
        const d = Math.hypot(b - cx, r - cy);
        const [tx, ty] = [(b - cx) / d, (r - cy) / d];
        const head = [1, -1].map((k) => `${(b - 7 * tx - k * 4.5 * ty).toFixed(1)} ${(r - 7 * ty + k * 4.5 * tx).toFixed(1)}`);
        return (
          <g key={i} className={pale(i) && (p[j] !== i || pale(j)) ? "arc arc--gone" : "arc"}>
            <path d={`M${a} ${r}Q${cx} ${cy.toFixed(1)} ${b} ${r}`} />
            {p[j] !== i && <path d={`M${head[0]}L${b} ${r}L${head[1]}`} />}
          </g>
        );
      })}
    </>
  );
}

/** So many uses after k steps, as a number that stays exact. */
const power = (k: number) => (k <= 10 ? `${2 ** k}` : `2^${k}`);

/** Undo a permutation, do it again under other names, see what is left, and go on with it. */
export default function OwnUse() {
  const [from, begin] = useState(0);
  const [x, become] = useState(FROM[0].x);
  const [steps, count] = useState(0);
  const [picks, pick] = useState(START);
  const n = x.length;
  const ready = picks.length === 3;
  const g = ready ? perm(n, picks) : null;
  const under = g && conj(g, x);
  const w = g && commutator(g, x);
  const left = w ? cycles(w).flat() : [];
  const same = (i: number) => !!under && under[i] === x[i];
  const at = (i: number) => 240 + (i - (n - 1) / 2) * 56;
  const reset = (i: number) => {
    begin(i);
    become(FROM[i].x);
    count(0);
    pick(START);
  };
  const touch = (i: number) => pick(picks.includes(i) ? picks.filter((j) => j !== i) : ready ? [i] : [...picks, i]);
  const circle = w && left.length === 3;
  let say = "";
  if (!w) say = `Touch ${NUMBER[3 - picks.length]} more ${picks.length === 2 ? "place" : "places"}. The renaming sends the first to the second, the second to the third and the third to the first.`;
  else if (!left.length) say = "Nobody notices this renaming, because it commutes with the permutation. Nothing is left. Take other places.";
  else if (circle) say = `A circle of three! It is a product of ${power(steps + 1)} uses of the permutation with which you began.`;
  else if (n === 4) say = "A double exchange again. With four places it is always one, whatever you choose. A fifth place would be needed.";
  else say = `Of ${NUMBER[n]} places only ${NUMBER[left.length]} still change. You could go on with this and undo it in the same way.`;
  return (
    <>
      <Choose names={FROM.map((f) => f.name)} at={from} on={reset} label="With what you begin" />
      <div className="duo">
        <svg viewBox="0 0 480 290" className="art renames" role="group" aria-label="The places in a row, above them the permutation, below them the same under the new names">
          <text x={8} y={22} data-start>
            now
          </text>
          <text x={8} y={282} data-start>
            under new names
          </text>
          <Arcs p={x} at={at} y={145} up pale={same} />
          {under && <Arcs p={under} at={at} y={145} up={false} pale={same} />}
          {x.map((_, i) => (
            <g
              key={i}
              role="button"
              tabIndex={0}
              aria-pressed={picks.includes(i)}
              aria-label={`Place ${i + 1}`}
              className="pick"
              transform={`translate(${at(i)} 145)`}
              onClick={() => touch(i)}
              onKeyDown={(e) => {
                if (e.key !== "Enter" && e.key !== " ") return;
                e.preventDefault();
                touch(i);
              }}
            >
              <circle r={27} className="hit" />
              <circle r={14} className={left.includes(i) ? "place place--left" : "place"} />
              {picks.includes(i) && <circle r={19} className="picked" />}
              <text y={6} className={left.includes(i) ? "sym--on" : undefined}>
                {i + 1}
              </text>
            </g>
          ))}
        </svg>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13.5em" } as React.CSSProperties}>
            <p className="lab">{steps === 0 ? "you have" : `you have, from ${power(steps)} uses`}</p>
            <p className="big">{show(x)}</p>
            <p className="lab">undone, and then done again under the names {g ? show(g) : "…"}, it leaves</p>
            <p className="big">{w ? show(w) : "…"}</p>
            <p>{say}</p>
          </div>
          <p className="hands__acts">
            <button
              type="button"
              className="btn btn--primary"
              disabled={!w || !left.length}
              onClick={() => {
                become(w!);
                count(steps + 1);
                pick([]);
              }}
            >
              Go on with this
            </button>
            <button type="button" className="btn" onClick={() => reset(from)}>
              Begin again
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
