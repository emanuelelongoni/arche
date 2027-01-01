"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { D4, S4, all, at, clock, generated, leftCosets, order, size, upTo, type Group } from "./groups";
import { El, Pieces } from "./parts";
import { sup, tight } from "./said";
import "./falls.css";
import { Raised } from "./raised";

const C12 = clock(12);
const V = generated(S4, [at(S4, "(1 2)(3 4)"), at(S4, "(1 3)(2 4)")]);
const GIVEN: { g: Group; name: string; N: number[]; x: number }[] = [
  { g: S4, name: "S₄ and V", N: V, x: at(S4, "(1 2 3 4)") },
  { g: C12, name: "clock and 0, 3, 6, 9", N: [0, 3, 6, 9], x: 2 },
  { g: D4, name: "square and e, r²", N: [0, 2], x: at(D4, "r") },
  { g: S4, name: "S₄ and A₄", N: all(S4).filter((x) => S4.lists[x].flatMap((v, i, l) => l.slice(i + 1).filter((w) => w < v)).length % 2 === 0), x: at(S4, "(1 2 3 4)") },
];
const own = kept({ at: 0, x: GIVEN[0].x });

/** The powers of an element g, up to e. Those in the normal subgroup N are marked: the first of them gives the order of gN. */
export default function Falls() {
  const { at: which, x } = own.use();
  const { g, N } = GIVEN[which];
  const n = (y: number) => g.names[y];
  const o = order(g, x);
  const powers = upTo(o - 1).reduce((p) => [...p, g.t[p.at(-1)!][x]], [x]);
  const k = powers.findIndex((y) => N.includes(y)) + 1;
  const index = size(g) / N.length;
  const pow = (i: number) => (g.sum ? `${i} · ${n(x)}` : i === 1 ? "g" : `g${sup(i)}`);
  const beside = leftCosets(g, N).find((p) => p.includes(x))!.find((y) => order(g, y) !== o);
  return (
    <Raised>
      <Choose names={GIVEN.map((q) => q.name)} at={which} on={(i) => own.set({ at: i, x: GIVEN[i].x })} label="A group and a normal subgroup N" />
      <div className="duo">
        <Pieces all={leftCosets(g, N)} label="The group, cut into cosets of N" under="Each frame is a coset, and N is the first one. Touch an element to take it for g.">
          {(y) => <El key={y} g={g} x={y} look={powers.slice(0, k).includes(y) ? (N.includes(y) ? "on" : "warm") : undefined} ring={y === x} pressed={y === x} on={() => own.set({ x: y })} />}
        </Pieces>
        <div>
          <div className="falls" role="img" aria-label={powers.map((y, i) => `${pow(i + 1)} is ${n(y)}`).join(", ")}>
            {powers.map((y, i) => (
              <span key={i} data-in={N.includes(y) || undefined} data-first={i + 1 === k || undefined}>
                <i>{pow(i + 1)}</i>
                <b>{tight(g, y)}</b>
              </span>
            ))}
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as CSSProperties}>
            <p className="big">
              {k === o ? `Both g and its coset have order ${o}.` : `g has order ${o}, and its coset has order ${k}.`}
            </p>
            <p>
              {k === 1 ? "g itself lies in N. In the quotient it is the identity." : k === o ? `The first ${g.sum ? "multiple" : "power"} that lies in N is the identity itself.` : `${pow(k)} = ${n(powers[k - 1])} is the first ${g.sum ? "multiple" : "power"} that lies in N. For the coset the walk ends here, and g still goes on.`}
            </p>
            <p>
              {beside !== undefined ? `Another member of the coset, ${n(beside)}, has order ${order(g, beside)}. But its coset is the same, so it comes into N at the same step. ` : ""}
              There are {index} cosets, and {k} divides {index}.
            </p>
          </div>
        </div>
      </div>
    </Raised>
  );
}
