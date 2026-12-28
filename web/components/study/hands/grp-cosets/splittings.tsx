"use client";

import type { CSSProperties } from "react";
import { Choose, kept } from "../kit";
import { S4, at, generated, leftCosets } from "./groups";
import { El, Pieces } from "./parts";
import { SPLIT, moves } from "./split";
import { and, count } from "./said";
import "./splittings.css";

/** Two permutations of four things. The second part of the text multiplies them. */
const own = kept({ a: at(S4, "(1 2)"), b: at(S4, "(1 2 3)"), next: "a" as "a" | "b" });
const V = generated(S4, [at(S4, "(1 2)(3 4)"), at(S4, "(1 3)(2 4)")]);
const COSETS = leftCosets(S4, V);
const of = (x: number) => COSETS.findIndex((p) => p.includes(x));
const SPOT: [number, number][] = [[14, 14], [66, 14], [66, 66], [14, 66]];
const NAMES = ["1 with 2", "1 with 3", "1 with 4"];
const n = (x: number) => S4.names[x];

/** Four points and two lines: which goes with which. */
const Split = ({ i, x }: { i: number; x: number }) => (
  <g transform={`translate(${x} 0)`}>
    {SPLIT[i].map(([a, b]) => (
      <path key={a} className="split" d={`M${SPOT[a - 1].join(" ")}L${SPOT[b - 1].join(" ")}`} />
    ))}
    {SPOT.map(([u, v], j) => (
      <g key={j}>
        <circle cx={u} cy={v} r={13} className="split__o" />
        <text x={u} y={v + 6}>
          {j + 1}
        </text>
      </g>
    ))}
  </g>
);
const X = (i: number) => 20 + i * 150;

/** What a permutation of four things does to the three splittings (`one`), and what a product does (`two`). */
export default function Splittings({ show = "one" }: { show?: "one" | "two" }) {
  const { a, b, next } = own.use();
  const ab = S4.t[a][b];
  const now = show === "one" ? a : ab;
  const to = moves(S4.lists[now]);
  const stay = to.filter((v, i) => v === i).length;
  const pick = (x: number) => (show === "one" ? own.set({ a: x }) : own.set(next === "a" ? { a: x } : { b: x }));
  return (
    <>
      {show === "two" && <Choose names={[`a = ${n(a)}`, `b = ${n(b)}`]} at={next === "a" ? 0 : 1} on={(i) => own.set({ next: i ? "b" : "a" })} label="Which factor is chosen below" />}
      <div className="duo">
        <Pieces all={COSETS} label="All permutations of four things" under={show === "one" ? "All 24 permutations. Touch one. Those in one frame do the same thing to the splittings." : `Touch a member for ${next}. The green one is the product ab, with b first.`}>
          {(x) => <El key={x} g={S4} x={x} look={x === now ? "on" : show === "one" ? (of(x) === of(a) ? "soft" : undefined) : x === a || x === b ? "warm" : of(x) === of(ab) ? "soft" : undefined} ring={show === "two" && x === (next === "a" ? a : b)} pressed={x === now} on={() => pick(x)} />}
        </Pieces>
        <div>
          <svg viewBox="0 0 420 266" className="art art--square splits" role="img" aria-label={to.map((v, i) => `${NAMES[i]} goes to ${NAMES[v]}`).join(", ")}>
            {to.map((v, i) => (
              <path key={i} className="hop hop-a" d={`M${X(i) + 40} 88L${X(v) + 40} 156`} />
            ))}
            {to.map((v, i) => (
              <circle key={i} cx={X(v) + 40} cy={158} r={4.5} className="dot-a" />
            ))}
            {[0, 1, 2].map((i) => (
              <Split key={i} i={i} x={X(i)} />
            ))}
            <g transform="translate(0 168)">
              {[0, 1, 2].map((i) => (
                <Split key={i} i={i} x={X(i)} />
              ))}
            </g>
          </svg>
          <div className="duo__say" aria-live="polite" style={{ "--say": "10.5em" } as CSSProperties}>
            {show === "one" ? (
              <>
                <p className="big">
                  {n(a)} {stay === 3 ? "leaves all three splittings as they are." : stay === 1 ? "keeps one splitting and exchanges the other two." : "moves all three splittings round."}
                </p>
                <p>
                  Exactly the same is done by {and(COSETS[of(a)].filter((x) => x !== a).map(n))}, and by no others.
                </p>
              </>
            ) : (
              <>
                <p className="big">ab = {n(ab)}</p>
                <p>
                  Take another member from the frame of a, or from the frame of b. The product changes, but it stays in {of(ab) === 0 ? "V" : `the frame of ${n(COSETS[of(ab)][0])}`}. {S4.t[b][a] === ab ? "" : of(S4.t[b][a]) === of(ab) ? `Here ba = ${n(S4.t[b][a])} is another element, in the same frame.` : `But ba = ${n(S4.t[b][a])} lies in another frame: this group of ${count(6, "coset")} is not abelian.`}
                </p>
              </>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
