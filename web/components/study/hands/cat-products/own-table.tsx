"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { LAWFUL, after, trouble, undoes, type Open } from "./tables";
import "./tables.css";

const NAMES = ["1", "a", "b"];
const GIVEN: { name: string; t: Open; as?: string }[] = [
  { name: "one place is wrong", t: [2, 0, 0, 2] },
  { name: "a third of a turn", t: [2, 0, 0, 1], as: "Read a and b as the turns by one third and by two thirds." },
  { name: "the numbers 1, −1, 0", t: [0, 2, 2, 2], as: "Read a as −1 and b as 0, and composing is multiplying." },
  { name: "the last one wins", t: [1, 1, 2, 2], as: "Read a as “paint it blue” and b as “paint it gold”. What is done last remains." },
];

/** One object with the arrows 1, a, b. The reader says how they are composed, and hears whether the laws hold. */
export default function OwnTable() {
  const [t, set] = useState<Open>(GIVEN[0].t);
  const at = GIVEN.findIndex((g) => g.t.join() === t.join());
  const bad = trouble(t);
  const n = (i: number) => NAMES[i];
  const undone = [1, 2].map((x) => undoes(t, x));
  const marked = (g: number, f: number) => !!bad && ((g === bad[0] && f === bad[1]) || (g === bad[1] && f === bad[2]));
  return (
    <>
      <p>One object, and the arrows 1, a and b. The entry in row g and column f is g ∘ f. Press the four open places until the two laws hold.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={at} on={(i) => set(GIVEN[i].t)} label="A table to begin with" />
      <div className="duo">
        <div className="compose">
          <span>g ∘ f</span>
          {NAMES.map((x) => (
            <span key={x}>{x}</span>
          ))}
          {NAMES.map((x, g) => [
            <span key={x}>{x}</span>,
            ...NAMES.map((y, f) =>
              g && f ? (
                <button key={y} type="button" data-same={marked(g, f) || undefined} aria-label={`${x} after ${y} is ${n(after(t, g, f))}`} onClick={() => set(t.map((v, k) => (k === (g - 1) * 2 + f - 1 ? (v + 1) % 3 : v)) as Open)}>
                  {n(after(t, g, f))}
                </button>
              ) : (
                <b key={y}>{n(after(t, g, f))}</b>
              ),
            ),
          ])}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          {bad ? (
            <>
              <p className="big">Here the brackets matter.</p>
              <p>
                ({n(bad[0])} ∘ {n(bad[1])}) ∘ {n(bad[2])} = {n(after(t, bad[0], bad[1]))} ∘ {n(bad[2])} = {n(after(t, after(t, bad[0], bad[1]), bad[2]))}
                <br />
                {n(bad[0])} ∘ ({n(bad[1])} ∘ {n(bad[2])}) = {n(bad[0])} ∘ {n(after(t, bad[1], bad[2]))} = {n(after(t, bad[0], after(t, bad[1], bad[2])))}
              </p>
              <p>So this is no category. The identity does its work, and that is not enough.</p>
            </>
          ) : (
            <>
              <p className="big">A category.</p>
              <p>
                {undone[0] >= 0 && undone[1] >= 0
                  ? "Every arrow can be undone."
                  : undone[0] >= 0
                    ? `a can be undone by ${n(undone[0])}, and b cannot be undone.`
                    : undone[1] >= 0
                      ? `b can be undone by ${n(undone[1])}, and a cannot be undone.`
                      : "Neither a nor b can be undone."}{" "}
                {after(t, 1, 2) === after(t, 2, 1) ? "It does not matter which of a and b comes first." : `The order matters: a ∘ b = ${n(after(t, 1, 2))}, but b ∘ a = ${n(after(t, 2, 1))}.`}
              </p>
              {at >= 0 && <p>{GIVEN[at].as}</p>}
            </>
          )}
          <p className="lab">Of the 81 ways to fill the four places, {LAWFUL} obey the laws.</p>
        </div>
      </div>
    </>
  );
}
