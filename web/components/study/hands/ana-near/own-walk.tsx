"use client";

import { Fragment, useState, type ReactNode } from "react";
import { Choose, Scrub, kept, signed } from "../kit";
import { fate, go, halvings, walk, type Step } from "./halving";
import "./near.css";

const GIVEN: { name: ReactNode; s: Step }[] = [
  { name: "the sums 1, 3, 7, 15", s: { a: 1, b: 2, from: 0 } },
  { name: "the sums 1, 5, 21, 85", s: { a: 1, b: 4, from: 0 } },
  { name: "multiply by −2 and add 9", s: { a: 9, b: -2, from: 1 } },
  { name: "multiply by 3 and add 2", s: { a: 2, b: 3, from: 0 } },
];
/** The reader's own step x -> a + bx, and the number it starts from. */
const own = kept<Step>(GIVEN[1].s);

export const Part = ({ k }: { k: number }) =>
  k === Infinity ? (
    0
  ) : k === 0 ? (
    1
  ) : (
    <span className="fr">
      <sup>1</sup>⁄<sub>{2 ** k}</sub>
    </span>
  );
const Goal = ({ g: [n, d] }: { g: [number, number] }) =>
  n % d === 0 ? (
    signed(n / d)
  ) : (
    <span className="fr">
      {n < 0 && "−"}
      <sup>{Math.abs(n)}</sup>⁄<sub>{d}</sub>
    </span>
  );
const times = (n: number, one = "once") => (n === 1 ? one : n === 2 ? "twice" : `${n} times`);

function WalkSays({ s }: { s: Step }) {
  const { usual, halving, goal } = fate(s);
  const k = halvings(s.b);
  const far = { still: "", arrives: "", gap: "", never: "", away: "In the usual sense it runs away.", "to-and-fro": "In the usual sense it goes to and fro between two numbers." }[usual];
  if (halving === "still") return <p className="big">Your step leaves {signed(s.from)} alone. The walk stands still.</p>;
  if (s.b === 0)
    return (
      <>
        <p className="big">Your step sends every number to {signed(s.a)}.</p>
        <p>After one step the walk has arrived, for every distance.</p>
      </>
    );
  if (halving === "never")
    return (
      <>
        <p className="big">Your walk does not settle.</p>
        <p>Each difference is {signed(s.b)} times the one before, and {signed(s.b)} is an odd number. So all of them can be halved equally often. {far}</p>
      </>
    );
  return (
    <>
      <p className="big">{halving === "arrives" ? <>Your walk settles, and it arrives at <Goal g={goal!} />.</> : "Your walk settles, and it arrives nowhere."}</p>
      <p>
        Each difference can be halved {times(k, "once")} more than the one before. {halving === "gap" && <>The step would leave <Goal g={goal!} /> alone, and this is no integer. </>}
        {far}
      </p>
    </>
  );
}

function Pair({ s }: { s: Step }) {
  const [x, setX] = useState(3);
  const [y, setY] = useState(7);
  const [u, v] = [go(s, x), go(s, y)];
  const k = halvings(s.b);
  const b = Math.abs(s.b);
  const rows: [ReactNode, number, number][] = [
    ["before", x, y],
    ["after", u, v],
  ];
  return (
    <div className="duo">
      <div className="worlds2">
        <span />
        <i>usual distance</i>
        <i>halving distance</i>
        {rows.map(([name, p, q], i) => (
          <Fragment key={i}>
            <span>
              {i ? (
                <>
                  {signed(p)} and {signed(q)}
                </>
              ) : (
                <>
                  <Scrub value={p} min={-20} max={20} label="First number" on={setX} /> and <Scrub value={q} min={-20} max={20} label="Second number" on={setY} />
                </>
              )}
              <small> {name}</small>
            </span>
            <b>{Math.abs(p - q)}</b>
            <b>
              <Part k={halvings(p - q)} />
            </b>
          </Fragment>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        {s.b === 0 ? (
          <p className="big">Your step puts all numbers on one point. Every distance becomes 0.</p>
        ) : (
          <>
            <p className="big">
              {b === 1 ? "It keeps every usual distance" : `It multiplies every usual distance by ${b}`}, {k ? <>and every halving distance by <Part k={k} />.</> : `${b === 1 ? "and" : "but keeps"} every halving distance${b === 1 ? " too" : ""}.`}
            </p>
            <p>{x === y ? "Here the two numbers are the same, and so are their images. Both distances are 0." : k ? `The difference is multiplied by ${signed(s.b)}. So it can be halved ${times(k)} more than before.` : `The difference is multiplied by ${signed(s.b)}, an odd number. So it can be halved as often as before.`}</p>
          </>
        )}
      </div>
    </div>
  );
}

/** The walk of the reader's step (`walk`), and what the step does to the distance of two numbers (`pair`). */
export default function OwnWalk({ show = "walk" }: { show?: "walk" | "pair" }) {
  const s = own.use();
  const w = walk(s, 7);
  return (
    <>
      <p>
        {show === "walk" ? "Make a walk of your own. " : "Your step: "}
        {show === "walk" && (
          <>
            Start at <Scrub value={s.from} min={-9} max={9} label="Start" on={(from) => own.set({ from })} />.{" "}
          </>
        )}
        {show === "walk" ? "At each step multiply by " : "multiply by "}
        <Scrub value={s.b} min={-6} max={6} label="Multiply by" on={(b) => own.set({ b })} /> and add <Scrub value={s.a} min={-9} max={9} label="Add" on={(a) => own.set({ a })} />.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.s.a === s.a && g.s.b === s.b && (show === "pair" || g.s.from === s.from))} on={(i) => own.set(GIVEN[i].s)} label="A walk to begin with" />
      {show === "pair" ? (
        <Pair s={s} />
      ) : (
        <div className="duo">
          <div className="strides" role="table" aria-label="The walk, and the halving distance from each number to the next">
            <div role="row" className="strides__head">
              <span role="columnheader">number</span>
              <span role="columnheader">to the next</span>
              <span role="columnheader">halving distance</span>
            </div>
            {w.slice(0, 7).map((x, i) => {
              const d = w[i + 1] - x;
              const k = halvings(d);
              return (
                <div key={i} role="row">
                  <b role="cell">{signed(x)}</b>
                  <span role="cell">
                    {d < 0 ? "−" : "+"} {Math.abs(d)}
                  </span>
                  <span role="cell" className="strides__bar">
                    <i style={{ width: `${k === Infinity ? 0 : 72 * 2 ** -k}%` }} />
                    <Part k={k} />
                  </span>
                </div>
              );
            })}
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
            <WalkSays s={s} />
          </div>
        </div>
      )}
    </>
  );
}
