"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { add, degree, isConstant, scale, shift, show, SYSTEMS, type Poly } from "./zeros";
import "./zeros.css";

type Row = { p: Poly; from: string };
const begin = (i: number): Row[] => SYSTEMS[i].fs.map((p) => ({ p, from: "given" }));

/** Calculate with polynomials that are 0 at every solution, until a constant appears. */
export default function Reason() {
  const [i, choose] = useState(0);
  const [rows, put] = useState(() => begin(0));
  const [picked, pick] = useState<number[]>([]);
  const [note, tell] = useState("");
  const start = (j: number) => (choose(j), put(begin(j)), pick([]), tell(""));
  const done = rows.some((r) => isConstant(r.p));
  const [a, b] = picked;
  /** Why a result is not written down, or "" if it is. */
  const refuse = (p: Poly) =>
    rows.length >= 12 ? "There is room for twelve lines only." : !Object.keys(p).length ? "The result is 0. This says nothing, so it is not written down." : degree(p) > 9 ? "The result has a degree above 9. There is no room for it here." : Object.values(p).some((c) => Math.abs(c) >= 1000) ? "The result has a coefficient of 1000 or more, or of −1000 or less. There is no room for it here." : "";
  const make = (p: Poly, from: string) => {
    const no = refuse(p);
    tell(no);
    if (!no) (put([...rows, { p, from }]), pick([rows.length]));
  };
  const one = (f: (p: Poly) => Poly, name: string) => <button type="button" disabled={picked.length !== 1 || done} onClick={() => make(f(rows[a].p), `line ${a + 1} times ${name}`)}>times {name}</button>;
  const two = (s: number, name: string) => <button type="button" disabled={picked.length !== 2 || done} onClick={() => make(add(rows[a].p, rows[b].p, s), `line ${a + 1} ${name} line ${b + 1}`)}>first {name} second</button>;
  return (
    <>
      <Choose names={SYSTEMS.map((s) => s.name)} at={i} on={start} label="The system" />
      <p>Each line is 0 at every solution. Choose one line and multiply it, or choose two and add or subtract them. The aim is a number that is not 0.</p>
      <div className="rz-list" role="group" aria-label="The lines">
        {rows.map((r, j) => (
          <button key={j} type="button" aria-pressed={picked.includes(j)} onClick={() => (tell(""), pick(picked.includes(j) ? picked.filter((k) => k !== j) : [...picked, j].slice(-2)))}>
            <span>{j + 1}.</span><span>{show(r.p)}</span><small>{r.from}</small>
          </button>
        ))}
      </div>
      <div className="choose" role="group" aria-label="What to do">
        {one((p) => shift(p, 1, 0), "x")}
        {one((p) => shift(p, 0, 1), "y")}
        {one((p) => scale(p, 2), "2")}
        {one((p) => scale(p, 3), "3")}
        {two(1, "plus")}
        {two(-1, "minus")}
      </div>
      <p className="big" aria-live="polite">{done ? "This number is 0 at every solution. So there is no solution in a field where it is not 0." : rows.length >= 12 ? "All twelve lines are used. Try a shorter way, or look for a solution." : "Exactly one of the four systems has a solution in the rational numbers. Which one?"}</p>
      <p aria-live="polite">{done ? "" : note}</p>
      <p>
        <button type="button" className="btn" disabled={rows.length === SYSTEMS[i].fs.length} onClick={() => (put(rows.slice(0, -1)), pick([]), tell(""))}>Take the last line away</button>{" "}
        <button type="button" className="btn" onClick={() => start(i)}>Begin again</button>
      </p>
    </>
  );
}
