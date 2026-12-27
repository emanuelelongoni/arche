"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { H, W, black, flip, kasteleyn, row, shape, termOf, tilings, twin } from "./pairings";
import { press } from "./parts";
import "./board.css";

const from = (rows: string[]) => new Set(rows.flatMap((r, i) => [...r].flatMap((c, j) => (c === "x" ? [i * W + j] : []))));
const GIVEN = [
  { name: "two by three", on: from([".xxx..", ".xxx.."]) },
  { name: "all of it", on: from(["xxxxxx", "xxxxxx", "xxxxxx", "xxxxxx"]) },
  { name: "stairs", on: from(["xx....", "xxxx..", "..xxxx", "....xx"]) },
  { name: "a ring", on: from([".xxx..", ".x.x..", ".xxx.."]) },
  { name: "two corners off", on: from([".xxx..", "xxxx..", "xxxx..", "xxx..."]) },
];
const SIDE = 72;
const PAD = 4;
const POWER = ["1", "i", "−1", "−i"];
const plural = (n: number, one: string) => `${n || "no"} ${n === 1 ? one : `${one}s`}`;

/** A board of the reader's own, all its tilings, and the determinant that is to count them. */
export default function Board() {
  const [on, setOn] = useState(GIVEN[0].on);
  const [mode, setMode] = useState(0);
  const all = tilings(on);
  const [tiling, setTiling] = useState(all[0]);
  const { whole, hole } = shape(on);
  const k = kasteleyn(on);
  const blacks = [...on].filter(black).length;
  const change = (next: Set<number>) => {
    setOn(next);
    setTiling(tilings(next)[0]);
  };
  const terms = [0, 1, 2, 3].map((p) => all.filter((t) => termOf(on, t) === p).length);
  const spot = (s: number) => [(s % W) * SIDE, row(s) * SIDE];
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.on.size === on.size && [...g.on].every((s) => on.has(s)))} on={(i) => change(GIVEN[i].on)} label="A board to begin with" />
      <div className="duo">
        <div>
          <svg viewBox={`${-PAD} ${-PAD} ${W * SIDE + 2 * PAD} ${H * SIDE + 2 * PAD}`} className="art art--square squares" role="group" aria-label="The board">
            {Array.from({ length: W * H }, (_, s) => {
              const [x, y] = spot(s);
              const act = () => {
                const next = new Set(on);
                if (!next.delete(s)) next.add(s);
                change(next);
              };
              return <rect key={s} x={x} y={y} width={SIDE} height={SIDE} className={on.has(s) ? (black(s) ? "sq sq--black" : "sq sq--white") : "sq"} {...(mode === 0 && { ...press(act), "aria-pressed": on.has(s), "aria-label": `Square in row ${row(s) + 1}, column ${(s % W) + 1}` })} />;
            })}
            {tiling?.map((d) => {
              const [x, y] = spot(d[0]);
              const flat = d[1] - d[0] === 1;
              const other = twin(tiling, d);
              return (
                <rect
                  key={d.join()}
                  x={x + 9}
                  y={y + 9}
                  width={(flat ? 2 : 1) * SIDE - 18}
                  height={(flat ? 1 : 2) * SIDE - 18}
                  rx={16}
                  className={mode ? (other ? "bone bone--free" : "bone") : "bone bone--still"}
                  {...(mode && other && { ...press(() => setTiling(flip(tiling, d, other))), "aria-label": `Turn the domino in row ${row(d[0]) + 1}, column ${(d[0] % W) + 1} with the one beside it` })}
                />
              );
            })}
          </svg>
          <Choose names={["change the squares", "turn the dominoes"]} at={mode} on={setMode} label="What a touch does" />
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p className="big">
            {!on.size ? "An empty board." : k === null ? "No tiling." : `Counted one by one: ${plural(all.length, "tiling")}. And |det K| = ${k}.`}
          </p>
          <p>
            {!on.size
              ? "It has one tiling, the one without dominoes. Touch some squares."
              : k === null
                ? `There are ${blacks} black and ${on.size - blacks} white squares, and each domino needs one of each.`
                : hole
                  ? `The board has a hole, and the theorem does not speak of it. ${all.length === k ? "Here the two numbers happen to be equal." : terms.some((t, i) => t && terms[(i + 2) % 4]) ? "Some terms have opposite signs, and they cancel." : ""}`
                  : !whole
                    ? "The board falls into parts. Each part counts for itself, and the counts are multiplied."
                    : all.length > 1
                      ? `Every one of the ${all.length} terms is ${POWER[terms.findIndex(Boolean)]}, if the squares are numbered row by row.`
                      : all.length
                        ? "One tiling, and one term."
                        : "As many black squares as white ones, and still there is no tiling."}
          </p>
          {tiling && on.size > 0 && (
            <p>
              The tiling that you see has the term {POWER[termOf(on, tiling)]}.{" "}
              {tiling.some((d) => twin(tiling, d)) ? (mode ? "Touch a domino that lies beside its like: the two turn together, and the term stays." : "Choose “turn the dominoes” to change it.") : all.length > 1 ? "No two of its dominoes can be turned. No flip leads to another tiling." : ""}
            </p>
          )}
        </div>
      </div>
    </>
  );
}
