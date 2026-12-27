"use client";

import { useState, type KeyboardEvent } from "react";
import { Choose, kept } from "../kit";
import { POINTS, boundary, closure, interior, name, nothing, orbit, same, swap, type Fill, type Pieces } from "./pieces";
import "./spaces.css";

const set = (gaps: Record<number, Fill>, at: number[]): Pieces => ({ gaps: Array.from({ length: POINTS + 1 }, (_, i) => gaps[i] ?? "none"), points: Array.from({ length: POINTS }, (_, i) => at.includes(i)) });
const GIVEN = [
  { name: "an interval with one end", a: set({ 2: "all" }, [1]) },
  { name: "with a hole", a: set({ 2: "all", 3: "all" }, []) },
  { name: "with a point apart", a: set({ 2: "all" }, [4]) },
  { name: "fractions", a: set({ 2: "frac" }, []) },
];
/** The reader's own set, the same in both parts of the text. */
const own = kept({ a: GIVEN[0].a });
const NEXT: Record<Fill, Fill> = { none: "all", all: "frac", frac: "none", rest: "none" };
const WORDS: Record<Fill, string> = { none: "nothing", all: "all numbers", frac: "the fractions", rest: "the other numbers" };
const [W, STEP] = [600, 92];
const X = (i: number) => W / 2 + (i - (POINTS - 1) / 2) * STEP;

/** A set on the line at the height y. A point that is not in it is shown where something of the set touches it. */
function Line({ a, y, two }: { a: Pieces; y: number; two?: boolean }) {
  const kind = two ? " numbers--two" : "";
  return (
    <>
      <path className="axis" d={`M0 ${y}H${W}`} />
      {a.gaps.map((g, i) => g !== "none" && <path key={i} className={`numbers numbers--${g}${kind}`} d={`M${i ? X(i - 1) : 0} ${y}H${i < POINTS ? X(i) : W}`} />)}
      {a.points.map((p, i) => (p || a.gaps[i] !== "none" || a.gaps[i + 1] !== "none") && <circle key={i} className={`numbers${kind}${p ? "" : " numbers--no"}`} cx={X(i)} cy={y} r={p ? 7 : 6} />)}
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
        <g key={i} {...press(`Between ${i} and ${i + 1}: ${WORDS[g]}`, () => own.set({ a: { ...a, gaps: a.gaps.map((v, j) => (j === i + 1 ? NEXT[v] : v)) } }))}>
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

const Row = ({ a, two }: { a: Pieces; two?: boolean }) => (
  <svg viewBox={`0 0 ${W} 26`} className="art art--square" aria-hidden="true">
    <Line a={a} y={13} two={two} />
  </svg>
);

function Three({ a }: { a: Pieces }) {
  const [k, i, b] = [closure(a), interior(a), boundary(a)];
  const [shut, open] = [same(a, k), same(a, i)];
  const thick = b.gaps.findIndex((g) => g === "all");
  return (
    <>
      <p className="lab">closure</p>
      <Row a={k} />
      <p className="lab">interior</p>
      <Row a={i} />
      <p className="lab">boundary</p>
      <Row a={b} two />
      <div className="duo__say" aria-live="polite" style={{ marginTop: 14, "--say": "6.5em" } as React.CSSProperties}>
        <p className="big">
          {shut && open ? "Your set is closed and open." : shut ? "Your set is closed. It has all that touches it." : open ? "Your set is open. It lies around each of its numbers." : "Your set is neither open nor closed."}
        </p>
        <p>
          {thick >= 0
            ? `The boundary contains the whole interval from ${thick - 1} to ${thick}: around each number there are numbers of the set and others.`
            : nothing(b)
              ? "It has no boundary."
              : `${b.points.filter(Boolean).length === 1 ? "One number is" : `${b.points.filter(Boolean).length} numbers are`} on the boundary, and ${shut ? "all of them belong" : ["none of them belongs", "one of them belongs"][b.points.filter((p, n) => p && a.points[n]).length] ?? "some of them belong"} to the set.`}
        </p>
      </div>
    </>
  );
}

/** The game: the sets that have come up, in the order in which they came. */
function Game({ a }: { a: Pieces }) {
  const [found, find] = useState<Pieces[]>([a]);
  const [at, go] = useState(0);
  const all = orbit(a).length;
  const move = (to: (b: Pieces) => Pieces) => {
    const b = to(found[at]);
    const i = found.findIndex((c) => same(b, c));
    go(i < 0 ? found.length : i);
    if (i < 0) find([...found, b]);
  };
  const done = found.length === all;
  return (
    <>
      <p className="hands__acts">
        <button type="button" className="btn btn--primary" onClick={() => move(closure)}>
          Add what touches
        </button>
        <button type="button" className="btn btn--primary" onClick={() => move(swap)}>
          Swap
        </button>
        <button
          type="button"
          className="drill__link"
          onClick={() => {
            find(orbit(a));
            go(0);
          }}
        >
          Show all that can come up
        </button>
      </p>
      <ol className="fourteen">
        {Array.from({ length: 14 }, (_, i) => (
          <li key={i} data-now={(i === at && i < found.length) || undefined}>
            {found[i] && <Row a={found[i]} />}
          </li>
        ))}
      </ol>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5.5em" } as React.CSSProperties}>
        <p className="big">
          {found.length === 1 ? "One set so far: your own." : `${found.length} different sets${done ? "." : " so far."}`} {done && (all === 14 ? "More is not possible, from any set in any space." : "That is all that your set gives.")}
        </p>
        <p>{!done ? "The marked one is where you are. If a move leads to a set that is there already, the mark goes back to it." : all === 14 ? "You have found a set that uses all the room there is." : "Change the set, so that closing and swapping go on finding something new."}</p>
      </div>
    </>
  );
}

/** One set of real numbers in two parts of the text: its closure, interior and boundary (`three`), and the game (`game`). */
export default function OwnSet({ show = "three" }: { show?: "three" | "game" }) {
  const { a } = own.use();
  return (
    <>
      <p>
        {show === "three" ? "A set of real numbers. " : "Your set again. "}
        Press between two numbers: first all numbers there belong to the set, then only the fractions, then none. Press a number to put it in or to take it out.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => same(g.a, a))} on={(i) => own.set({ a: GIVEN[i].a })} label="A set to begin with" />
      <Edit a={a} />
      {show === "three" ? <Three a={a} /> : <Game key={name(a)} a={a} />}
    </>
  );
}
