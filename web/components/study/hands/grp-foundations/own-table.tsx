"use client";

import type { ReactNode } from "react";
import { Choose, Scrub, kept } from "../kit";
import { upTo } from "./groups";
import { bracketsMatter, cannotCancel, halves, isGroup, type Table } from "./tables";
import "./parts.css";
import "./own-table.css";

const LETTERS = "pqr";
/** The reader's own operation, and the letter that is to be the identity. */
const own = kept<{ t: Table; e: number }>({ t: [[0, 1], [0, 1]], e: 0 });
const GIVEN: { name: string; t: Table; e: number }[] = [
  { name: "always the second", t: [[0, 1], [0, 1]], e: 0 },
  { name: "always the same", t: [[0, 0], [0, 0]], e: 0 },
  { name: "a group", t: [[0, 1, 2], [1, 2, 0], [2, 0, 1]], e: 0 },
  { name: "three that only look like one", t: [[0, 1, 2], [2, 0, 1], [1, 2, 0]], e: 0 },
];

function Halves({ t, e }: { t: Table; e: number }) {
  const h = halves(t, e);
  const [E, x] = [LETTERS[e], (i: number) => LETTERS[i]];
  const line = (at: number, holds: string, fails: (i: string) => ReactNode) => <li data-no={at >= 0 || undefined}>{at < 0 ? holds : fails(x(at))}</li>;
  const wrong = bracketsMatter(t);
  const all = upTo(t.length);
  return (
    <>
      <p className="big">{isGroup(t) ? "This is a group." : "This is not a group."}</p>
      <ul className="holds">
        <li data-no={!!wrong || undefined}>
          {wrong
            ? `Brackets matter: (${wrong.map(x).slice(0, 2).join("")})${x(wrong[2])} = ${x(t[t[wrong[0]][wrong[1]]][wrong[2]])}, but ${x(wrong[0])}(${wrong.map(x).slice(1).join("")}) = ${x(t[wrong[0]][t[wrong[1]][wrong[2]]])}.`
            : "Brackets do not matter."}
        </li>
        {line(h.left, `${E} does nothing from the left.`, (i) => `${E} does something from the left: ${E}${i} = ${x(t[e][LETTERS.indexOf(i)])}.`)}
        {line(h.right, `${E} does nothing from the right.`, (i) => `${E} does something from the right: ${i}${E} = ${x(t[LETTERS.indexOf(i)][e])}.`)}
        {line(h.before, `Each a has a b with ba = ${E}.`, (i) => `No b satisfies b${i} = ${E}.`)}
        {line(h.behind, `Each a has a b with ab = ${E}.`, (i) => `No b satisfies ${i}b = ${E}.`)}
      </ul>
      {!isGroup(t) && !wrong && all.length > 1 && <p>Can you make it a group by changing a few places?</p>}
    </>
  );
}

function Cancel({ t }: { t: Table }) {
  const [l, r, wrong] = [cannotCancel(t, "left"), cannotCancel(t, "right"), bracketsMatter(t)];
  const x = (i: number) => LETTERS[i];
  return (
    <>
      <p className="big">{l && r ? "One cannot cancel on either side." : l ? "One can cancel on the right only." : r ? "One can cancel on the left only." : "One can cancel on both sides."}</p>
      <ul className="holds">
        <li data-no={!!l || undefined}>{l ? `Row ${x(l[0])} holds ${x(t[l[0]][l[1]])} twice: ${x(l[0])}${x(l[1])} = ${x(l[0])}${x(l[2])}.` : "In each row every letter stands exactly once. So ax = b can always be solved."}</li>
        <li data-no={!!r || undefined}>{r ? `Column ${x(r[0])} holds ${x(t[r[1]][r[0]])} twice: ${x(r[1])}${x(r[0])} = ${x(r[2])}${x(r[0])}.` : "In each column every letter stands exactly once. So ya = b can always be solved."}</li>
        <li data-no={!!wrong || undefined}>{wrong ? "But brackets matter here." : "Brackets do not matter."}</li>
      </ul>
      <p>{isGroup(t) ? "So it is a group. Nobody had to ask for an identity." : wrong ? (l || r ? "It is not a group." : "So it is not a group, although every equation can be solved.") : "It is not a group."}</p>
    </>
  );
}

/** A multiplication table with one to three letters, which the reader fills: which halves of the laws hold (`halves`), and where one can cancel (`cancel`). */
export default function OwnTable({ show = "halves" }: { show?: "halves" | "cancel" }) {
  const { t, e } = own.use();
  const n = t.length;
  const size = (to: number) => own.set({ t: upTo(to).map((i) => upTo(to).map((j) => Math.min(t[i]?.[j] ?? (i + j) % to, to - 1))), e: Math.min(e, to - 1) });
  const Say = show === "halves" ? Halves : Cancel;
  return (
    <>
      <p>
        {show === "halves" ? "An operation" : "Your operation"} on <Scrub value={n} min={1} max={3} px={30} label="Number of letters" on={size} /> {n === 1 ? "letter" : "letters"}. Touch a place of the table to change the product that stands there.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String(g.t) === String(t) && g.t.length === n)} on={(i) => own.set({ t: GIVEN[i].t, e: GIVEN[i].e })} label="An operation to begin with" />
      <div className="duo">
        <div>
          <div className="optable" style={{ "--n": n } as React.CSSProperties}>
            <span className="sym">x \ y</span>
            {upTo(n).map((y) => (
              <span key={y}>{LETTERS[y]}</span>
            ))}
            {t.map((row, i) => [
              <span key={i}>{LETTERS[i]}</span>,
              ...row.map((v, j) => (
                <button key={`${i},${j}`} type="button" aria-label={`${LETTERS[i]} times ${LETTERS[j]} is ${LETTERS[v]}`} data-v={v} onClick={() => own.set({ t: t.map((r, k) => r.map((w, l) => (k === i && l === j ? (w + 1) % n : w))) })}>
                  {LETTERS[v]}
                </button>
              )),
            ])}
          </div>
          {show === "halves" && (
            <div className="optable__e">
              <span className="lab">as the identity try</span>
              <Choose names={upTo(n).map((i) => LETTERS[i])} at={e} on={(i) => own.set({ e: i })} label="The letter that is to be the identity" />
            </div>
          )}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": show === "halves" ? "21em" : "18em" } as React.CSSProperties}>
          <Say t={t} e={e} />
        </div>
      </div>
    </>
  );
}
