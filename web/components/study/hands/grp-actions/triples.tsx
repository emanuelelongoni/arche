"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { GROUPS, families, family } from "./rings";
import "./triples.css";

const ALL = GROUPS.map(families);

/** All triples with the product e, one in each place of the table. The reader turns one, and sees its family. */
export default function Triples() {
  const [which, choose] = useState(0);
  const [[a, b], put] = useState<[number, number]>([1, 3]);
  const g = GROUPS[which];
  const { of, three, one } = ALL[which];
  const all = family(g, a, b);
  const [now, next] = [all[0], all[1] ?? all[0]];
  const size = g.names.length;
  const inIt = (i: number, j: number) => all.some(([x, y]) => x === i && y === j);
  const say = (t: number[]) => t.map((x) => g.names[x]).join(", ");
  return (
    <>
      <Choose
        names={GROUPS.map((x) => x.name)}
        at={which}
        on={(i) => {
          choose(i);
          put([1, i ? 2 : 3]);
        }}
        label="Which group"
      />
      <div className="duo">
        <div className="triples" style={{ "--n": size } as React.CSSProperties}>
          <span className="sym">a \ b</span>
          {g.names.map((n) => (
            <span key={n}>{n}</span>
          ))}
          {g.names.map((n, i) => [
            <span key={n}>{n}</span>,
            ...g.names.map((_, j) => (
              <button
                key={`${i},${j}`}
                type="button"
                aria-label={`The triple that begins with ${g.names[i]}, ${g.names[j]}`}
                data-one={!of.get(`${i},${j}`) || undefined}
                data-with={inIt(i, j) || undefined}
                data-now={(i === a && j === b) || undefined}
                onClick={() => put([i, j])}
              >
                {of.get(`${i},${j}`) || "•"}
              </button>
            )),
          ])}
        </div>
        <div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "15.5em" } as React.CSSProperties}>
            <p className="lab">a and b are yours, and c is what then remains</p>
            <p className="big">{say(now)}</p>
            <p>{all.length === 1 ? (a ? `It does not change when it is turned. So ${g.names[a]}, three times, gives e.` : "It does not change when it is turned. It is the one that we knew beforehand.") : `Turned once it is ${say(next)}. After three turns it is back. The three have the number ${of.get(`${a},${b}`)}.`}</p>
            <p>
              In all {size * size} triples: {three} families of three, and {one === 1 ? "one triple" : `${one} triples`} that no turn changes, marked •. {size % 3 ? `${size * size} is not a multiple of 3, and only e, e, e is sure to be left.` : ""}
            </p>
          </div>
          <p className="hands__acts">
            <button type="button" className="btn btn--primary" onClick={() => put([next[0], next[1]])}>
              Turn it
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
