"use client";

import { useState } from "react";
import { listed } from "../alg-shared/press";
import { height, same, type Shelf } from "./trees";
import "../alg-shared/small.css";

/** The reader binds books into new books. The book of all books on the shelf is never one of them. */
export default function Bookbinder() {
  const [shelf, print] = useState<Shelf>([[], [0]]);
  const [take, setTake] = useState<number[]>([0, 1]);
  const [said, say] = useState("");
  const n = shelf.length;
  const all = shelf.map((_, i) => i);
  const bind = (o: number[]) => {
    const old = shelf.findIndex((b) => same(b, o));
    if (old >= 0) return say(`This is book ${old + 1}. It stands on the shelf already.`);
    print([...shelf, o]);
    setTake([]);
    say(
      same(o, all)
        ? `Book ${n + 1} is a new one. All ${n} books of the shelf are bound into it, and none of them is bound into itself. So it cannot be one of the ${n}.`
        : `Book ${n + 1} contains ${o.length ? `the ${o.length === 1 ? "book" : "books"} ${listed(o.map((i) => i + 1))}` : "nothing"}. They were all there before it.`,
    );
  };
  return (
    <>
      <p>On the shelf stand the books that are finished. Press those that you want to bind into a new one.</p>
      <div className="keyrow" role="group" aria-label="The shelf" style={{ alignItems: "flex-end", minHeight: 132 }}>
        {shelf.map((b, i) => (
          <button key={i} type="button" aria-pressed={take.includes(i)} aria-label={`Book ${i + 1}, ${b.length ? `with ${listed(b.map((j) => j + 1))}` : "empty"}`} onClick={() => setTake(take.includes(i) ? take.filter((t) => t !== i) : [...take, i].sort((x, y) => x - y))} style={{ height: 62 + 10 * Math.min(6, height(shelf, i)), minWidth: 58, ...(take.includes(i) ? { background: "var(--canopy)", color: "var(--air)" } : {}) }}>
            <b style={{ display: "block" }}>{i + 1}</b>
            <span style={{ fontSize: ".8em" }}>{b.length ? (b.length < 4 ? b.map((j) => j + 1).join(" ") : `${b.length} books`) : "empty"}</span>
          </button>
        ))}
      </div>
      <div className="hands__acts">
        <button type="button" className="btn btn--primary" disabled={n >= 12} onClick={() => bind(take)}>
          Bind {take.length ? listed(take.map((i) => i + 1)) : "nothing"}
        </button>
        <button type="button" className="btn" disabled={n >= 12} onClick={() => bind(all)}>
          Bind all {n}
        </button>
        <button type="button" className="btn" onClick={() => (print([[], [0]]), setTake([0, 1]), say(""))}>
          Clear the shelf
        </button>
      </div>
      <div aria-live="polite" style={{ minHeight: "7em", marginTop: 12 }}>
        <p className="big">{n >= 12 ? "The shelf is full, and there would always be another one." : `${n} books, and one more is always possible.`}</p>
        <p>{said || "Try to make a book that contains every book, also itself."}</p>
      </div>
    </>
  );
}
