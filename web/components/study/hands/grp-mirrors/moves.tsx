"use client";

import { useMemo, useState } from "react";
import { Choose } from "../kit";
import { SHELF, SOLID, done, moves, reach, type Table } from "./moves.ts";
import "./mirrors.css";

const TASKS: { name: string; t: Table; from: string; to: string }[] = [
  { name: "The two lists", t: SHELF, from: "121321", to: "323123" },
  { name: "A list that is too long", t: SHELF, from: "13212312", to: "" },
  { name: "Another one", t: SHELF, from: "2312132", to: "" },
  { name: "Mirrors of the cube", t: SOLID, from: "232321323", to: "" },
];
const least = (t: Table, w: string) => Math.min(...[...reach(t, w).keys()].map((x) => x.length));

/** A word, and the parts of it that a move can change. */
export default function Moves() {
  const [n, go] = useState(0);
  const [road, set] = useState([TASKS[0].from]);
  const { t, from, to } = TASKS[n];
  const word = road[road.length - 1];
  const start = (i: number) => (go(i), set([TASKS[i].from]));
  const end = useMemo(() => least(t, from), [t, from]);
  const list = moves(t, word);
  const there = to ? word === to : word.length === end;
  return (
    <>
      <Choose names={TASKS.map((x) => x.name)} at={n} on={start} label="Which word" />
      <p className="wordline">
        {[...word].map((c, i) => <span key={i} className="letter">{c}</span>)}
        {!word && <i>no letter</i>}
        {to && <span className="wordline__to"> to {to}</span>}
      </p>
      <div className="choose" role="group" aria-label="The moves that are possible now">
        {list.map((v) => (
          <button key={v.at} type="button" onClick={() => set([...road, done(word, v)])}>
            <span className="moved">{word.slice(0, v.at)}<b>{word.slice(v.at, v.at + v.n)}</b>{word.slice(v.at + v.n)}</span> {v.to ? <>to {word.slice(0, v.at)}<b>{v.to}</b>{word.slice(v.at + v.n)}</> : "goes away"}
          </button>
        ))}
      </div>
      <div className="choose">
        <button type="button" disabled={road.length < 2} onClick={() => set(road.slice(0, -1))}>Take the last move back</button>
        <button type="button" disabled={road.length < 2} onClick={() => set([from])}>Begin again</button>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5.5em" } as React.CSSProperties}>
        <p>{road.length - 1} {road.length === 2 ? "move" : "moves"} so far. {n === 3 ? <>Here the product of 1 and 2 has order 3, that of 2 and 3 has order <b>4</b>, and that of 1 and 3 has order 2.</> : <>The product of 1 and 2 has order 3, that of 2 and 3 has order 3, and that of 1 and 3 has order 2.</>}</p>
        {there ? (
          to ? <p>You have turned the first list into the second.</p> : <p>{word.length} letters are left. No word with this value is shorter.</p>
        ) : to ? null : <p>This word is not yet shortest. If no pair goes away, make a move that keeps the number of letters.</p>}
      </div>
    </>
  );
}
