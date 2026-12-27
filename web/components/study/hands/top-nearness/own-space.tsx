"use client";

import { useState, type KeyboardEvent } from "react";
import { Choose, kept } from "../kit";
import { classes, closed, discrete, namings, opens, toggle, type Order } from "./order";
import "./spaces.css";

const with_ = (n: number, arrows: [number, number][]): Order => {
  const le = discrete(n);
  for (const [x, y] of arrows) le[x - 1][y - 1] = true;
  return closed(le);
};
const FIRST = with_(3, [[1, 2]]);
/** The reader's own space, and what the last press has done. */
const own = kept<{ le: Order; said: string; fresh: [number, number][] }>({ le: FIRST, said: "", fresh: [] });
const GIVEN = [
  { name: "three points", le: FIRST },
  { name: "four points", le: with_(4, [[1, 3], [1, 4], [2, 3], [2, 4]]) },
];
const PLACES: Record<number, [number, number][]> = { 3: [[80, 320], [380, 320], [230, 70]], 4: [[80, 330], [380, 330], [80, 70], [380, 70]] };
const list = (all: (string | number)[]) => (all.length < 2 ? `${all[0]}` : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);
const braces = (u: number[], n: number) => (!u.length ? "∅" : u.length === n ? "X" : `{${u.map((x) => x + 1).join(", ")}}`);
const TOTAL: Record<number, number> = { 3: 29, 4: 355 };

function press(x: number, y: number) {
  const { le } = own.now();
  const t = toggle(le, x, y);
  own.set({
    le: t.le,
    fresh: t.added,
    said:
      t.by !== undefined
        ? `This arrow cannot go alone. As long as ${x + 1} ≤ ${t.by + 1} and ${t.by + 1} ≤ ${y + 1}, there is ${x + 1} ≤ ${y + 1}.`
        : t.added.length
          ? `The second law has added ${list(t.added.map(([a, b]) => `${a + 1} ≤ ${b + 1}`))}.`
          : "",
  });
}

/** The points and a place for each arrow. `at` is the point where a sequence stays, and `limits` are its limits. */
function Points({ le, fresh, at, limits = [] }: { le: Order; fresh: [number, number][]; at?: number; limits?: number[] }) {
  const n = le.length;
  const where = PLACES[n];
  return (
    <svg viewBox="0 0 460 400" className="art art--square" role="group" aria-label="The arrows of your space">
      {where.flatMap(([ax, ay], x) =>
        where.map(([bx, by], y) => {
          if (x === y) return null;
          const l = Math.hypot(bx - ax, by - ay);
          const [ux, uy] = [(bx - ax) / l, (by - ay) / l];
          // To the right of the way from x to y, so that the arrow back has its own place.
          const p = (d: number, side: number) => `${(ax + ux * d - uy * side).toFixed(1)} ${(ay + uy * d + ux * side).toFixed(1)}`;
          const line = `M${p(32, 13)}L${p(l - 32, 13)}`;
          const on = le[x][y];
          return (
            <g
              key={`${x}${y}`}
              className="press"
              role="button"
              tabIndex={0}
              aria-pressed={on}
              aria-label={`Arrow from ${x + 1} to ${y + 1}`}
              onClick={() => press(x, y)}
              onKeyDown={(e: KeyboardEvent) => {
                if (e.key !== "Enter" && e.key !== " ") return;
                e.preventDefault();
                press(x, y);
              }}
            >
              <path className="slot__hit" d={line} />
              <path className={`slot${on ? " slot--on" : ""}${fresh.some(([a, b]) => a === x && b === y) ? " slot--new" : ""}`} d={on ? `${line}M${p(l - 45, 6)}L${p(l - 32, 13)}L${p(l - 45, 20)}` : line} />
            </g>
          );
        }),
      )}
      {where.map(([x, y], i) => (
        <g key={i}>
          <circle className={`place${limits.includes(i) ? " place--limit" : ""}`} cx={x} cy={y} r={at === i ? 25 : 21} style={at === i ? { strokeWidth: 4, stroke: "var(--ink)" } : undefined} />
          <text x={x} y={y + 7} className="cap">
            {i + 1}
          </text>
        </g>
      ))}
    </svg>
  );
}

/** A finite space drawn with arrows, in three parts of the text: its open sets (`opens`), the limits of a sequence that stays (`limits`), and its place among the 29 (`count`). */
export default function OwnSpace({ show = "opens" }: { show?: "opens" | "limits" | "count" }) {
  const { le, said, fresh } = own.use();
  const [stay, choose] = useState(1);
  const n = le.length;
  const y = Math.min(stay, n - 1);
  const all = opens(le);
  const limits = le.flatMap((row, x) => (row[y] ? [x] : []));
  const together = classes(le);
  const pairs = le.flat().filter(Boolean).length - n;
  const named = namings(le);
  return (
    <>
      <p>{show === "opens" ? "Make a space of your own. Press the place of an arrow to draw it, and press again to take it away." : "Your space again. You may go on changing it."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={n - 3} on={(i) => own.set({ le: GIVEN[i].le, said: "", fresh: [] })} label="How many points" />
      <div className="duo duo--even">
        <Points le={le} fresh={fresh} at={show === "limits" ? y : undefined} limits={show === "limits" ? limits : []} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {show === "opens" && (
            <>
              <p className="big">{all.length} open sets</p>
              <p>{all.map((u) => braces(u, n)).join(", ")}</p>
              <p>
                {together.some((c) => c.length > 1)
                  ? `No open set tells ${list(together.find((c) => c.length > 1)!.map((x) => x + 1))} apart.`
                  : pairs
                    ? `The smallest one around ${le.findIndex((r) => r.filter(Boolean).length > 1) + 1} is ${braces(le[le.findIndex((r) => r.filter(Boolean).length > 1)].flatMap((v, z) => (v ? [z] : [])), n)}.`
                    : "Without arrows every set is open."}
              </p>
            </>
          )}
          {show === "limits" && (
            <>
              <p>A sequence always stays at the point</p>
              <Choose names={le.map((_, i) => i + 1)} at={y} on={choose} label="Where the sequence stays" />
              <p className="big">
                It converges to {list(limits.map((x) => x + 1))}
                {limits.length === 1 ? " and to no other point." : "."}
              </p>
              <p>{limits.length === 1 ? `No arrow leads to ${y + 1}, so each other point has an open set without it.` : `From ${list(limits.filter((x) => x !== y).map((x) => x + 1))} an arrow leads to ${y + 1}. So every open set there contains ${y + 1}.`}</p>
            </>
          )}
          {show === "count" && (
            <>
              <p className="big">
                {together.length === n ? "Any two points are told apart." : together.length === 1 ? "All points lie in one class." : `${together.length} classes: ${together.map((c) => braces(c, 9)).join(", ")}.`}
              </p>
              <p>
                {pairs ? `There ${pairs === 1 ? "is 1 pair" : `are ${pairs} pairs`} x ≠ y with x ≤ y.` : "There is no arrow at all."}{" "}
                {named === 1 ? "However one writes the names at the points, it stays the same topology. So this shape stands for 1" : `Write the names 1 to ${n} at the points in all possible ways, and you get ${named} different topologies`} of the {TOTAL[n]}.
              </p>
            </>
          )}
          {said && <p>{said}</p>}
        </div>
      </div>
    </>
  );
}
