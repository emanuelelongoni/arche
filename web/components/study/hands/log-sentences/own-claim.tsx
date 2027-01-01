"use client";

import { useState } from "react";
import { listed } from "../alg-shared/press";
import { Choose } from "../kit";
import { back, type May } from "./tables";
import "../alg-shared/small.css";

const GIVEN: { name: string; may: May }[] = [
  { name: "if a vowel, then even", may: [[true, true], [false, true]] },
  { name: "if even, then a vowel", may: [[true, false], [true, true]] },
  { name: "a vowel exactly if even", may: [[true, false], [false, true]] },
  { name: "a vowel, or even, or both", may: [[false, true], [true, true]] },
];
const CARDS = [
  { face: "E", side: "p", v: 1, other: ["an odd number", "an even number"] },
  { face: "K", side: "p", v: 0, other: ["an odd number", "an even number"] },
  { face: "4", side: "q", v: 1, other: ["a consonant", "a vowel"] },
  { face: "7", side: "q", v: 0, other: ["a consonant", "a vowel"] },
] as const;

/** A claim about cards is a square with four fields, some of them forbidden. A card must be turned if what one sees leaves the question open. */
export default function OwnClaim() {
  const [may, put] = useState<May>([[true, true], [true, false]]);
  const cards = CARDS.map((c) => ({ ...c, b: back(may, c.side, c.v) }));
  const turn = cards.filter((c) => c.b[0] !== c.b[1]).map((c) => c.face);
  const out = cards.filter((c) => !c.b[0] && !c.b[1]).map((c) => c.face);
  const flip = (p: number, q: number) => put(may.map((r, i) => r.map((o, j) => (i === p && j === q ? !o : o))) as unknown as May);
  return (
    <>
      <p>Make a claim of your own. Press a kind of card to forbid it, or to allow it again.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.may.join() === may.join())} on={(i) => put(GIVEN[i].may)} label="A claim to begin with" />
      <div className="duo duo--even">
        <table className="cellgrid">
          <thead>
            <tr>
              <th />
              <th>even</th>
              <th>odd</th>
            </tr>
          </thead>
          <tbody>
            {[1, 0].map((p) => (
              <tr key={p}>
                <th scope="row">{p ? "vowel" : "consonant"}</th>
                {[1, 0].map((q) => (
                  <td key={q}>
                    <button type="button" style={{ minWidth: 88, minHeight: 56 }} aria-pressed={!may[p][q]} aria-label={`${p ? "A vowel" : "A consonant"} with an ${q ? "even" : "odd"} number: ${may[p][q] ? "allowed" : "forbidden"}`} data-lit={may[p][q] || undefined} onClick={() => flip(p, q)}>
                      {may[p][q] ? "allowed" : "forbidden"}
                    </button>
                  </td>
                ))}
              </tr>
            ))}
          </tbody>
        </table>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          <p className="big">{out.length ? `${out.length > 1 ? `${listed(out)} refute` : `${out[0]} refutes`} it already.` : turn.length ? `Turn ${listed(turn)}.` : "Turn none."}</p>
          <div className="verdicts">
            {cards.flatMap((c) => [
              <span key={`${c.face}a`} style={{ fontWeight: 600 }}>
                {c.face}
              </span>,
              <span key={`${c.face}b`}>{c.b[0] === c.b[1] ? (c.b[0] ? "whatever is on the back, nothing can go wrong" : "whatever is on the back, it is forbidden") : `on the back there must be ${c.other[c.b[1] ? 1 : 0]}`}</span>,
            ])}
          </div>
        </div>
      </div>
    </>
  );
}
