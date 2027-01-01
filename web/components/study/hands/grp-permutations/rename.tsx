"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { Rings, Written, count } from "./draw";
import { after, exchanged, renamed, same, shuffle, upTo, type Perm } from "./perm";

const ANNA = shuffle(8);
/** What each person calls the place that Anna calls 0, 1, …, 7. */
const NAMES: { name: string; r: Perm }[] = [
  { name: "as Anna", r: upTo(8) },
  { name: "as Ben", r: upTo(8).map((i) => 7 - i) },
  { name: "as Clara", r: [6, 0, 1, 3, 2, 5, 4, 7] },
];
/** Renamings that leave the note as it is: a circle turned, the circles exchanged, the two places that stay exchanged. */
const QUIET: { name: string; r: Perm }[] = [
  { name: "Turn the first circle", r: [0, 2, 4, 3, 1, 5, 6, 7] },
  { name: "Turn the second", r: [0, 1, 2, 6, 4, 3, 5, 7] },
  { name: "Exchange the two circles", r: [0, 3, 6, 1, 5, 4, 2, 7] },
  { name: "Exchange the two that stay", r: [7, 1, 2, 3, 4, 5, 6, 0] },
];

/** Anna's shuffle, told with the reader's own numbers. With `show=unnoticed` one collects the renamings that leave the note as it was. */
export default function Rename({ show = "note" }: { show?: "note" | "unnoticed" }) {
  const quiet = show === "unnoticed";
  const [r, put] = useState<Perm>(quiet ? upTo(8) : [0, 1, 2, 5, 4, 3, 6, 7]);
  const [held, hold] = useState<number | null>(null);
  const [found, find] = useState<string[]>([upTo(8).join()]);
  const note = renamed(r, ANNA);
  const alike = same(note, ANNA);
  const go = (q: Perm) => {
    put(q);
    if (same(renamed(q, ANNA), ANNA) && !found.includes(q.join())) find([...found, q.join()]);
  };
  const press = (x: number) => {
    if (held === null) return hold(x);
    if (held !== x) go(exchanged(r, held, x));
    hold(null);
  };
  return (
    <>
      <p>{quiet ? "Again your numbers are in the circles, and Anna's beside them. Look for numberings with which you write exactly what she wrote." : "The same shuffle. Your numbers stand in the circles, and Anna's beside them. Press two of yours to exchange them."}</p>
      {!quiet && <Choose names={NAMES.map((x) => x.name)} at={NAMES.findIndex((x) => same(x.r, r))} on={(i) => go(NAMES[i].r)} label="Numbers as somebody has them" />}
      <div className="duo">
        <Rings
          p={ANNA}
          H={250}
          gap={78}
          names={(x) => r[x]}
          look={(x) => (held === x ? "spot--other" : "")}
          press={press}
          label="The places of the shuffle with your numbers"
          inner={(g) =>
            g.points.map((x, i) => {
              const t = (2 * Math.PI * i) / g.points.length - Math.PI / 2;
              const far = g.r + 34;
              return (
                <text key={x} className="small" x={(g.x + far * Math.cos(t)).toFixed(1)} y={(g.y + far * Math.sin(t) + 6).toFixed(1)}>
                  {x}
                </text>
              );
            })
          }
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="lab">You write</p>
          <p className="big">
            <Written p={note} />
          </p>
          {quiet ? (
            <p>
              {alike ? "Nobody notices: this is Anna's note." : "This is another note than Anna's."} You have found {count(found.length, "numbering")} of the 36 that give hers, her own among them.
            </p>
          ) : (
            <p>
              {alike
                ? same(r, upTo(8))
                  ? "These are Anna's own numbers, and so her note."
                  : "This is Anna's note, although you have other numbers than she."
                : note.join() === renamed(NAMES[2].r, ANNA).join()
                  ? "This is Clara's note."
                  : "Another note than Anna's, about the same shuffle."}{" "}
              Two circles of three, and two places that stay: this is so with every numbering. So Dan's note, with its circle of four, never comes.
            </p>
          )}
        </div>
      </div>
      {quiet && (
        <p className="hands__acts">
          {QUIET.map((q) => (
            <button key={q.name} type="button" className="btn" onClick={() => go(after(r, q.r))}>
              {q.name}
            </button>
          ))}
        </p>
      )}
    </>
  );
}
