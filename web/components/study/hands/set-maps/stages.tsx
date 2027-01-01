"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { Layers } from "./layers";
import { upTo } from "./maps";
import { classes } from "./sets";
import { count, listed } from "./words";

const LETTERS = "abcde";
const GIVEN = [
  { name: "merges and misses", f: [1, 3, 1, 4, 3] },
  { name: "forgets everything", f: [2, 2, 2, 2, 2] },
  { name: "forgets nothing", f: [1, 0, 3, 2, 4] },
];

/** A map of the reader's own from five letters to five numbers, taken apart into sorting, matching and including. */
export default function Stages() {
  const [f, set] = useState(GIVEN[0].f);
  const all = classes(f, 5);
  const values = all.map((c) => f[c[0]]);
  const merged = all.filter((c) => c.length > 1).map((c) => listed(c.map((x) => LETTERS[x])));
  const missed = upTo(5).filter((y) => !values.includes(y)).map((y) => y + 1);
  return (
    <>
      <p>Pull a letter sideways until its value below is the one you want.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.f.join() === f.join())} on={(i) => set(GIVEN[i].f)} label="A map to begin with" />
      <div className="duo">
        <Layers
          label="From above: the letters, their classes, the values, and all numbers"
          drop={128}
          pitch={96}
          left={70}
          goal={3}
          send={(i, y) => set(f.map((v, j) => (j === i ? y : v)))}
          rows={[
            { names: [...LETTERS], tone: () => "a", title: "X", says: (i) => `${LETTERS[i]}, goes to ${f[i] + 1}` },
            { names: all.map((c) => `[${LETTERS[c[0]]}]`), tone: () => "a", title: "X/∼" },
            { names: values.map((v) => `${v + 1}`), tone: () => "a", title: "f(X)" },
            { names: upTo(5).map((y) => `${y + 1}`), tone: (y) => (values.includes(y) ? "a" : "off"), title: "Y" },
          ]}
          steps={[{ f: f.map((v) => values.indexOf(v)), on: (i) => all[values.indexOf(f[i])].length > 1 }, { f: upTo(all.length) }, { f: values }]}
        />
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p>
            <b>Sort.</b> {merged.length ? `Here your map forgets: it makes no difference between ${merged.join(", nor between ")}.` : "Your map forgets nothing. Every class has one element."}
          </p>
          <p>
            <b>Match.</b> {count(all.length, "class", "classes")}, {count(all.length, "value")}. Only the names change.
          </p>
          <p>
            <b>Include.</b> {missed.length ? `Now ${listed(missed)} ${missed.length === 1 ? "is" : "are"} there too, though no letter goes there.` : "Nothing is added. Every number is a value."}
          </p>
        </div>
      </div>
    </>
  );
}
