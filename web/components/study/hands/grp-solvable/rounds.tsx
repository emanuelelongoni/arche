"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { clever, cyc, one, rounds, same, show, type Perm } from "./perm";
import { Shelf } from "./shelf";

function any(n: number): Perm {
  const p = [...one(n)];
  for (let i = n - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [p[i], p[j]] = [p[j], p[i]];
  }
  return p;
}
const eight = (n: number) => one(8).map(() => any(n));
const FIRST = [
  [[1, 2]], [[2, 3, 4]], [[1, 3, 2, 4]], [[1, 4]], [[1, 2, 3]], [[2, 4]], [[1, 4, 3, 2]], [[1, 2], [3, 4]],
].map((c) => cyc(4, ...c));

/** Eight rearrangements, and three rounds of commutators. */
export default function Rounds() {
  const [n, books] = useState(4);
  const [g, set] = useState<Perm[]>(FIRST);
  const [tries, count] = useState<number | null>(null);
  const table = rounds(g);
  const end = table[3][0];
  const start = (m: number, l: Perm[]) => (books(m), set(l), count(null));
  return (
    <>
      <Choose names={["Four books", "Five books"]} at={n - 4} on={(i) => start(i + 4, eight(i + 4))} label="How many books" />
      <p>Eight rearrangements. Press one to draw it again at random. The same one can come again.</p>
      <div className="gs-list" role="group" aria-label="The eight rearrangements">
        {g.map((a, i) => (
          <button key={i} type="button" onClick={() => set(g.map((b, j) => (j === i ? any(n) : b)))}>
            {show(a)}
          </button>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
        {["First", "Second", "Third"].map((w, k) => (
          <div key={w} className="gs-row">
            <span>{w} round</span>
            <div className="gs-list">
              {table[k + 1].map((a, i) => (
                <span key={i}>{show(a)}</span>
              ))}
            </div>
          </div>
        ))}
        <Shelf turned={end} />
        <p>The numbers in a cycle are the names of the books. (1 2 3) puts 2 where 1 stands, 3 where 2 stands, and 1 where 3 stands.</p>
        <p className="big">{same(end, one(n)) ? "All books are back." : "The books are not back."}</p>
        {tries !== null && <p>In {tries} of 1000 random choices they were back.</p>}
      </div>
      <div className="choose">
        <button type="button" onClick={() => set(eight(n))}>
          Choose at random
        </button>
        {n === 5 && (
          <button type="button" onClick={() => set(clever(3, [1, 2, 3]))}>
            Choose cleverly
          </button>
        )}
        <button type="button" onClick={() => count(one(1000).filter(() => same(rounds(eight(n))[3][0], one(n))).length)}>
          Try 1000 times
        </button>
      </div>
    </>
  );
}
