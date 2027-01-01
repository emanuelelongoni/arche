"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { Net } from "./net";
import { along, orbit, type Shuffle } from "./shuffles.ts";
import "./coverings.css";

const PAIRS: { name: string; a: Shuffle; b: Shuffle }[] = [
  { name: "a = (1 2), b = (2 3)", a: [1, 0, 2], b: [0, 2, 1] },
  { name: "a = b = (1 2 3)", a: [1, 2, 0], b: [1, 2, 0] },
  { name: "a = (1 2 3), b = (1 2)", a: [1, 2, 0], b: [1, 0, 2] },
];
const key = (l: number[]) => l.map((i) => i + 1).join("");
/** The six lists in the order of a walk that uses a and b in turn, or piece by piece. */
const ORDER = ["123", "213", "312", "321", "231", "132"];
const PIECES = ["123", "231", "312", "132", "213", "321"];
const list = (s: string) => [...s].map((c) => +c - 1);

/** Lists of three sheets as knots, moved by the loops a and b. */
export default function Lists() {
  const [i, setI] = useState(0);
  const [at, setAt] = useState([0, 1, 2]);
  const { a, b } = PAIRS[i];
  const names = i === 1 ? PIECES : ORDER;
  const index = (l: number[]) => names.indexOf(key(l));
  const knots: [number, number][] = names.map((_, k) => (i === 1 ? [(k < 3 ? 175 : 465) + 90 * Math.sin((2 * Math.PI * k) / 3), 190 - 90 * Math.cos((2 * Math.PI * k) / 3)] : [320 + 138 * Math.sin((2 * Math.PI * k) / 6), 185 - 138 * Math.cos((2 * Math.PI * k) / 6)]));
  const move = (g: Shuffle) => names.map((n) => index(along(list(n), g)));
  const piece = orbit([0, 1, 2], [(l) => along(l, a), (l) => along(l, b)], key).length;
  const home = key(at) === "123";
  return (
    <>
      <p>Each knot is a list of the three sheets. The shuffle of a loop is applied to every entry of the list, and some entries may stay as they are. Go along a (full lines) or b (broken lines).</p>
      <div className="rows">
        <Choose names={PAIRS.map((p) => p.name)} at={i} on={(k) => (setI(k), setAt([0, 1, 2]))} label="What the loops do with the sheets" />
      </div>
      <div className="choose" role="group" aria-label="Go along a loop">
        <button type="button" onClick={() => setAt(along(at, a))}>
          go along a
        </button>
        <button type="button" onClick={() => setAt(along(at, b))}>
          go along b
        </button>
      </div>
      <svg viewBox="0 0 640 372" className="art cov" role="img" aria-label={`The six lists. You are at the list ${key(at)}.`}>
        <Net at={knots} a={move(a)} b={move(b)} names={names} r={27} on={index(at)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.2em" } as React.CSSProperties}>
        <p className="big">
          List {key(at)}. Lists that hang together: {piece}.
        </p>
        <p>{home ? "Here each sheet is in its place." : `The sheet 1 has been carried to ${at[0] + 1}, the sheet 2 to ${at[1] + 1}, and the sheet 3 to ${at[2] + 1}.`}</p>
      </div>
    </>
  );
}
