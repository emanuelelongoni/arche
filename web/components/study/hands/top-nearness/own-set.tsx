"use client";

import { type KeyboardEvent } from "react";
import { Choose, kept } from "../kit";
import { POINTS, WORDS, more, nothing, play, same, type Fill, type Pieces } from "./pieces";
import "./spaces.css";

const set = (gaps: Record<number, Fill>, at: number[]): Pieces => ({ gaps: Array.from({ length: POINTS + 1 }, (_, i) => gaps[i] ?? "none"), points: Array.from({ length: POINTS }, (_, i) => at.includes(i)) });
const GIVEN = [
  { name: "an interval and fractions", a: set({ 2: "all", 4: "frac" }, [1]) },
  { name: "two slits", a: set({ 1: "all", 2: "all", 3: "all" }, []) },
  { name: "an interval and a number", a: set({ 2: "all" }, [4]) },
  { name: "nothing", a: set({}, []) },
];
/** The reader's own set, the same in both parts of the text. */
const own = kept({ a: GIVEN[0].a });
const NEXT: Record<Fill, Fill> = { none: "all", all: "frac", frac: "none", rest: "none" };
const SAYS: Record<Fill, string> = { none: "nothing", all: "all numbers", frac: "the fractions", rest: "the other numbers" };
const [W, STEP] = [600, 92];
const X = (i: number) => W / 2 + (i - (POINTS - 1) / 2) * STEP;

/** A set on the line at the height y. A point that is not in it is shown where something of the set touches it. */
function Line({ a, y }: { a: Pieces; y: number }) {
  return (
    <>
      <path className="axis" d={`M0 ${y}H${W}`} />
      {a.gaps.map((g, i) => g !== "none" && <path key={i} className={`numbers numbers--${g}`} d={`M${i ? X(i - 1) : 0} ${y}H${i < POINTS ? X(i) : W}`} />)}
      {a.points.map((p, i) => (p || a.gaps[i] !== "none" || a.gaps[i + 1] !== "none") && <circle key={i} className={`numbers${p ? "" : " numbers--no"}`} cx={X(i)} cy={y} r={p ? 7 : 6} />)}
    </>
  );
}

/** The set as something to press: above the line the intervals, below it the points. */
function Edit({ a }: { a: Pieces }) {
  const press = (label: string, on: () => void) => ({
    className: "press",
    role: "button",
    tabIndex: 0,
    "aria-label": label,
    onClick: on,
    onKeyDown: (e: KeyboardEvent) => {
      if (e.key !== "Enter" && e.key !== " ") return;
      e.preventDefault();
      on();
    },
  });
  return (
    <svg viewBox={`0 0 ${W} 100`} className="art art--square numbers__edit" role="group" aria-label="Your set A">
      <Line a={a} y={42} />
      {a.gaps.slice(1, POINTS).map((g, i) => (
        <g key={i} {...press(`Between ${i} and ${i + 1}: ${SAYS[g]}`, () => own.set({ a: { ...a, gaps: a.gaps.map((v, j) => (j === i + 1 ? NEXT[v] : v)) } }))}>
          <rect className="area" x={X(i) + 4} y={2} width={STEP - 8} height={54} rx={8} />
        </g>
      ))}
      {a.points.map((p, i) => (
        <g key={i} {...press(`The number ${i}: ${p ? "in" : "out"}`, () => own.set({ a: { ...a, points: a.points.map((v, j) => (j === i ? !v : v)) } }))}>
          <rect className="area" x={X(i) - 32} y={60} width={64} height={40} rx={8} />
          <text x={X(i)} y={87} className="cap">
            {i}
          </text>
        </g>
      ))}
    </svg>
  );
}

const Row = ({ a }: { a: Pieces }) => (
  <svg viewBox={`0 0 ${W} 26`} className="art art--square" aria-hidden="true">
    <Line a={a} y={13} />
  </svg>
);

/** The outside, taken three times, and what the second and the third have that the set and the first have not. */
function Outsides({ a }: { a: Pieces }) {
  const [one, two, three] = ["o", "oo", "ooo"].map((w) => play(w, a));
  const [won, lost, late] = [more(a, two), more(two, a), more(one, three)];
  return (
    <>
      {[one, two, three].map((b, i) => (
        <div key={i}>
          <p className="lab">{["outside", "second outside", "third outside"][i]}</p>
          <Row a={b} />
        </div>
      ))}
      <div className="duo__say outsides__say" aria-live="polite">
        <p className="big">{late ? "The third outside is not the first." : "The third outside is the first again."}</p>
        <p>
          {late && `It has ${late} in addition. `}
          {nothing(a) ? "Everything is outside the empty set, and nothing is outside everything." : !won && !lost ? "The second outside is your set itself." : `Compared with your set, the second outside has ${[won && `won ${won}`, lost && `lost ${lost}`].filter(Boolean).join(", and it has ")}.`}
        </p>
      </div>
    </>
  );
}

/** The seven sets and their swaps, each with the first one before it that is the same. */
function Fourteen({ a }: { a: Pieces }) {
  const rows = [...WORDS, ...WORDS.map((w) => `s${w}`)].map((word) => ({ word, b: play(word, a) }));
  const first = rows.map(({ b }) => rows.findIndex((r) => same(r.b, b)));
  const many = new Set(first).size;
  const sign = (word: string) => <i>{word}A</i>;
  const twice = first.findIndex((f, i) => f !== i && i < WORDS.length);
  return (
    <>
      <ol className="fourteen">
        {rows.map(({ word, b }, i) => (
          <li key={word}>
            <span className="fourteen__name">{sign(word)}</span>
            {first[i] === i ? <Row a={b} /> : <span className="fourteen__same">= {sign(rows[first[i]].word)}</span>}
          </li>
        ))}
      </ol>
      <div className="duo__say fourteen__say" aria-live="polite">
        <p className="big">{many === 14 ? "Fourteen different sets. No set in any space gives more." : `${many} different sets.`}</p>
        <p>
          {many === 14 ? (
            "Take one of its pieces away again. Do two sets become one?"
          ) : twice < 0 ? (
            "The seven on one side are different, but one of them is the swap of another."
          ) : (
            <>
              For your set {sign(rows[twice].word)} is the same as {sign(rows[first[twice]].word)}. Change the set so that they come apart.
            </>
          )}
        </p>
      </div>
    </>
  );
}

/** One set of real numbers in two parts of the text: its outsides (`outsides`), and the fourteen sets that two moves give (`fourteen`). */
export default function OwnSet({ show = "outsides" }: { show?: "outsides" | "fourteen" }) {
  const { a } = own.use();
  return (
    <>
      <p>
        {show === "outsides" ? "A set of real numbers. " : "Your set again. Can you make all fourteen different? "}
        Press between two numbers: first all numbers there belong to the set, then only the fractions, then none. Press a number to put it in or to take it out.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.a, a))} on={(i) => own.set({ a: GIVEN[i].a })} label="A set to begin with" />
      <Edit a={a} />
      {show === "outsides" ? <Outsides a={a} /> : <Fourteen a={a} />}
    </>
  );
}
