"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { Combination } from "../lin-shared/parts";
import { choices, type V3 } from "./keep";
import "./names.css";

type Item = { id: number; v: V3 };
const list = (...v: V3[]): Item[] => v.map((x, id) => ({ id, v: x }));
const GIVEN = [
  { name: "the list of the text", items: list([1, 0, 1], [2, 0, 2], [0, 1, 1], [1, 1, 2], [0, 0, 1]) },
  { name: "all in one plane", items: list([1, -1, 0], [0, 1, -1], [1, 0, -1], [1, 1, -2]) },
  { name: "with 0 in front", items: list([0, 0, 0], [1, 2, 3], [2, 4, 6], [1, 0, 0]) },
];
const triple = (v: V3) => `(${v.map(signed).join(", ")})`;

/** A list of vectors that is read from the front. The reader moves a vector to the front, or puts one of their own there. */
export default function KeepNew() {
  const [at, choose] = useState(0);
  const [items, set] = useState(GIVEN[0].items);
  const [mine, setMine] = useState<V3>([1, 1, 0]);
  const vectors = items.map((o) => (o.id < 0 ? mine : o.v));
  const how = choices(vectors);
  const n = how.filter((h) => !h).length;
  const front = (k: number) => set([items[k], ...items.filter((_, i) => i !== k)]);
  const added = items.some((o) => o.id < 0);
  return (
    <>
      <p>Read the list from the top. Touch a vector, and it goes to the front. Which ones are kept now?</p>
      <Choose
        names={GIVEN.map((g) => g.name)}
        at={at}
        on={(i) => {
          choose(i);
          set(GIVEN[i].items);
        }}
        label="A list to begin with"
      />
      <ol className="news">
        {items.map((o, k) => {
          const h = how[k];
          return (
            <li key={o.id} data-new={!h || undefined}>
              <button type="button" onClick={() => front(k)} aria-label={`${triple(vectors[k])} to the front`}>
                {triple(vectors[k])}
              </button>
              <span>{!h ? "new, and kept" : h.some(({ c }) => c[0]) ? <>= <Combination of={h.map(({ i, c }) => ({ c, v: triple(vectors[i]) }))} /></> : "is 0, and reached from nothing"}</span>
            </li>
          );
        })}
      </ol>
      <div className="duo__say" aria-live="polite" style={{ "--say": "4.5em" } as React.CSSProperties}>
        <p className="big">
          {n} kept, {items.length - n} left out.
        </p>
        <p>
          {added ? "Your own vector is" : "Put a vector of your own in front:"} (
          {mine.map((x, i) => (
            <span key={i}>
              {i > 0 && ", "}
              <Scrub value={x} min={-4} max={4} px={18} label={`Your vector, number ${i + 1}`} on={(v) => setMine(mine.map((o, j) => (j === i ? v : o)) as V3)} />
            </span>
          ))}
          ).{" "}
          {!added && (
            <button type="button" className="drill__link" onClick={() => set([{ id: -1, v: mine }, ...items])}>
              Put it in front
            </button>
          )}
        </p>
      </div>
    </>
  );
}
