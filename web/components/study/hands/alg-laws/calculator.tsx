"use client";

import { useState } from "react";
import { Choose, kept, signed } from "../kit";
import { ALGEBRAS, PLACES, open, read, usual, value, type Tree } from "./words";
import "../alg-shared/small.css";

const GIVEN = ["· + 2 3 4", "+ 2 · 3 4", "+ · 2 − 5 · + 1 1 4"];
const own = kept({ word: ["·", "+", "2", "3"] });
const LONGEST = 13;

function Stairs({ at, word }: { at: number[]; word: string[] }) {
  const [W, STEP] = [430, 31];
  const y = (n: number) => 150 - n * 24;
  return (
    <svg viewBox={`0 0 ${W} 190`} className="art art--square" role="img" aria-label={`Open places: ${at.join(", ")}`}>
      <path className="axis" d={`M10 ${y(0)}H${W - 10}`} />
      <path className="goal" d={at.map((n, i) => `${i ? `V${y(n)}` : `M10 ${y(n)}`}H${10 + (i + 1) * STEP}`).join("")} style={{ stroke: "var(--canopy)", strokeWidth: 2.4 }} />
      {word.map((s, i) => (
        <text key={i} x={10 + (i + 1) * STEP} y={y(0) + 26}>
          {s}
        </text>
      ))}
    </svg>
  );
}

type Spot = { sign: string; v: number; x: number; y: number; up?: [number, number] };
function spots(t: Tree, a: number) {
  const out: Spot[] = [];
  let ends = 0;
  const go = (s: Tree, depth: number): Spot => {
    const below = s.of.map((k) => go(k, depth + 1));
    const me: Spot = { sign: s.sign, v: value(s, ALGEBRAS[a].a), x: below.length ? below.reduce((n, b) => n + b.x, 0) / below.length : ends++, y: depth };
    below.forEach((b) => (b.up = [me.x, me.y]));
    out.push(me);
    return me;
  };
  go(t, 0);
  return { all: out, ends, deep: Math.max(...out.map((o) => o.y)) };
}

function Rising({ tree, a }: { tree: Tree; a: number }) {
  const { all, ends, deep } = spots(tree, a);
  const at = (x: number, y: number): [number, number] => [+(((x + 0.5) * 420) / ends).toFixed(1), 30 + y * 62];
  return (
    <svg viewBox={`0 0 420 ${70 + deep * 62}`} className="art art--square" role="img" aria-label="The formula as a tree, with the values that rise in it" style={{ maxWidth: 520 }}>
      {all.map((s, i) => s.up && <path key={i} className="axis" d={`M${at(s.x, s.y)}L${at(...s.up)}`} />)}
      {all.map((s, i) => {
        const [x, y] = at(s.x, s.y);
        const left = s.up && s.x < s.up[0];
        return (
          <g key={i} transform={`translate(${x} ${y})`}>
            <circle r={17} fill="var(--air-2)" stroke="var(--moss)" />
            <text dominantBaseline="central" style={{ fill: "var(--ink)" }}>
              {s.sign}
            </text>
            <text x={left ? -22 : 24} y={-10} style={{ fill: "var(--other)", fontWeight: 600, textAnchor: left ? "end" : "start" }}>
              {signed(s.v)}
            </text>
          </g>
        );
      })}
    </svg>
  );
}

/** The reader types a formula, symbol before arguments. The calculator counts open places (`stairs`). Then the same formula gets its value in several algebras (`values`). */
export default function Calculator({ show = "stairs" }: { show?: "stairs" | "values" }) {
  const { word } = own.use();
  const [a, pick] = useState(1);
  const at = open(word);
  const left = at.at(-1)!;
  const type = (s: string) => own.set({ word: [...word, s] });
  const room = (s: string) => left > 0 && word.length + 1 + left - 1 + (PLACES[s] ?? 0) <= LONGEST;
  const given = GIVEN.findIndex((g) => g === word.join(" "));
  const choose = <Choose names={GIVEN} at={given} on={(i) => own.set({ word: GIVEN[i].split(" ") })} label="A formula to begin with" />;
  if (show === "values") {
    const over = left === 0;
    const tree = read(over ? word : GIVEN[0].split(" "));
    const v = value(tree, ALGEBRAS[a].a);
    return (
      <>
        <p>{over ? "This is the formula that you have typed." : `Your formula above is not over yet. So here is ${GIVEN[0]}.`} What do you want to know about it?</p>
        <Choose names={ALGEBRAS.map((x) => x.name)} at={a} on={pick} label="In which algebra" />
        <div className="duo">
          <Rising tree={tree} a={a} />
          <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
            <p className="lab">{usual(tree)}</p>
            <p className="big">{["Its value is", "Its length is", "Its tree has", "At its ends stand"][a]} {signed(v)}{["", "", v === 1 ? " level" : " levels", v === 1 ? " number" : " numbers"][a]}.</p>
            <p>{ALGEBRAS[a].rule} Only the algebra has changed. The way up the tree is the same.</p>
          </div>
        </div>
      </>
    );
  }
  return (
    <>
      <p>Type a formula of your own, each symbol before the things it is applied to. The key “−” changes the sign of one thing.</p>
      {choose}
      <div className="keyrow">
        {["+", "·", "−", "1", "2", "3", "4", "5"].map((s) => (
          <button key={s} type="button" disabled={!room(s)} onClick={() => type(s)} aria-label={{ "+": "plus", "·": "times", "−": "change of sign" }[s] ?? s}>
            {s}
          </button>
        ))}
        <button type="button" disabled={!word.length} onClick={() => own.set({ word: word.slice(0, -1) })}>
          take back
        </button>
        <button type="button" disabled={!word.length} onClick={() => own.set({ word: [] })}>
          new
        </button>
      </div>
      <div className="duo">
        <Stairs at={at} word={word} />
        <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
          <p className="lab">on the display</p>
          <p className="big">{left ? "nothing yet" : signed(value(read(word), ALGEBRAS[0].a))}</p>
          <p>{left ? `${left === 1 ? "One place is" : `${left} places are`} open. ${left === 1 ? "A number would close it, and the formula would be over." : `At least ${left} more keys are needed.`}` : `No place is open, so it is over: ${usual(read(word))}. Another key would have nowhere to go.`}</p>
        </div>
      </div>
    </>
  );
}
