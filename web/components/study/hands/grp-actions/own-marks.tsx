"use client";

import { kept } from "../kit";
import { Chip, count, listed } from "../grp-shared/board";
import { generated, orbits, order, perm, written } from "../grp-shared/groups";
import "./marks.css";

/** The moves from which the reader's group is made. All leave the point 5 alone. */
const MOVES = [perm(5, [1, 2]), perm(5, [3, 4]), perm(5, [1, 2], [3, 4]), perm(5, [1, 3], [2, 4]), perm(5, [1, 2, 3]), perm(5, [1, 2, 3, 4])];
const own = kept({ in: [0, 1] });
const made = new Map<string, ReturnType<typeof generated>>();
export const groupOf = (which: number[]) => {
  const key = which.join();
  if (!made.has(key)) made.set(key, generated("G", 5, which.map((i) => MOVES[i])));
  return made.get(key)!;
};

/** The grid of the pairs of an element and a point that it leaves alone, for a group that the reader makes. */
export default function OwnMarks({ show = "grid" }: { show?: "grid" | "divide" }) {
  const { in: which } = own.use();
  const g = groupOf(which);
  const n = order(g);
  const parts = orbits(5, g.perms);
  const points = parts.flat();
  const fix = g.perms.map((p) => p.filter((y, x) => x === y).length);
  const total = fix.reduce((a, b) => a + b, 0);
  const heights = points.map((x) => g.perms.filter((p) => p[x] === x).length);
  const even = heights.every((h) => h === heights[0]);
  const grid = (
    <div className="marks" data-many={n > 8 || undefined} role="img" aria-label={`${total} marks in ${n} rows and 5 columns`}>
      <span />
      {points.map((x) => (
        <b key={x}>{x + 1}</b>
      ))}
      <b />
      {g.perms.map((p, r) => [
        <span key={r}>{g.names[r]}</span>,
        ...points.map((x) => <i key={`${r},${x}`} data-orbit={parts.findIndex((o) => o.includes(x)) % 2} data-on={p[x] === x || undefined} />),
        <b key={`${r}n`}>{fix[r]}</b>,
      ])}
      <span />
      {heights.map((h, i) => (
        <b key={i}>{h}</b>
      ))}
      <b>{total}</b>
    </div>
  );
  return (
    <>
      <p>{show === "grid" ? "Make a group of your own: press the moves that shall be in it. All their products come with them." : "Your group again. Would it have been enough to divide?"}</p>
      <div className="boxes" style={{ marginBottom: 18 }} role="group" aria-label="Moves in the group">
        {MOVES.map((m, i) => (
          <Chip key={i} name={written(m)} now={false} mark={which.includes(i) ? "on" : undefined} on={() => own.set({ in: which.includes(i) ? which.filter((j) => j !== i) : [...which, i].sort() })} />
        ))}
      </div>
      <div className="duo">
        {grid}
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {show === "grid" ? (
            <>
              <p className="big">
                {total} marks, {count(n, "element")}, {count(parts.length, "orbit")}.
              </p>
              <p>
                {total}/{n} = {parts.length}. The orbits are {listed(parts.map((o) => `{${o.map((x) => x + 1).join(", ")}}`))}.
              </p>
              <p>
                Under each orbit there are {n} marks:{" "}
                {listed(parts.map((o) => (o.length === 1 ? `one column with ${n}` : `${o.length} columns with ${n / o.length}`)).filter((x, i, a) => a.indexOf(x) === i))}.
              </p>
            </>
          ) : (
            <>
              <p className="big">
                5 points, {count(n, "element")}: {n === 1 ? "one may divide by 1." : 5 % n ? `5/${n} is not even a whole number.` : `5/${n} = ${5 / n}.`}
              </p>
              <p>
                {n === 1
                  ? "Only e is there, and it leaves every point alone. Every point is an orbit by itself."
                  : `Below the columns stand ${listed([...new Set(heights)].sort((a, b) => a - b))}. ${even ? `They are equal, so all orbits have ${n / heights[0]} points.` : "They are not equal, so the orbits have different sizes, and there is no size by which to divide the points."}`}
              </p>
              <p>{n > 1 && `The marks can be divided: ${total}/${n} = ${parts.length}. The point 5 alone, which nothing moves, has as many marks as the group has elements.`}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
