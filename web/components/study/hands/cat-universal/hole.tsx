"use client";

import { useState, type ReactNode } from "react";
import { Choose } from "../kit";
import "./hole.css";

/** `bad`: the sentences of the proof that become false. 0: the composite, 1: the identity. */
const WORDS: { name: string; word: string; bad: number[]; says: ReactNode }[] = [
  {
    name: "respects the mark",
    word: "homomorphism that respects the mark",
    bad: [],
    says: "Every sentence is right. Two such homomorphisms, one after the other, still send the mark to the mark, and so does the identity.",
  },
  {
    name: "goes upwards",
    word: "arrow of an order",
    bad: [],
    says: "In an order there is an arrow from X to Y exactly if X ≤ Y. The proof is right here too. That k and l undo each other now says only this: X ≤ Y and Y ≤ X. If different elements never lie below each other, then X = Y.",
  },
  {
    name: "degree at most 2",
    word: "map ℝ → ℝ given by a polynomial of degree at most 2",
    bad: [0],
    says: (
      <>
        The identity x is one. But if k and l both are x<sup>2</sup>, then l ∘ k is x<sup>4</sup>. Two of them, one after the other, need not be one again.
      </>
    ),
  },
  {
    name: "moves something",
    word: "map that moves something",
    bad: [0, 1],
    says: "The identity moves nothing, so it is none. And if k exchanges two things and l exchanges them back, l ∘ k is none either. Nobody can say any longer that the two are equal because there is only one.",
  },
];

/** The proof with the hole, and four words to put into it. */
export default function Hole() {
  const [at, put] = useState(0);
  const { word, bad, says } = WORDS[at];
  const w = <b>{word}</b>;
  return (
    <>
      <p>Put a word into the hole.</p>
      <Choose names={WORDS.map((o) => o.name)} at={at} on={put} label="The word in the hole" />
      <p className="filled">
        Let X and Y both be best. Then there is exactly one {w} from X to Y, call it k, and exactly one from Y to X, call it l. Now <span data-bad={bad.includes(0) || undefined}>l ∘ k is {word.startsWith("arrow") ? "an" : "a"} {w} from X to X</span>, and <span data-bad={bad.includes(1) || undefined}>the identity is one too</span>. There is only one. So l ∘ k is the identity, and in the same way k ∘ l is.
      </p>
      <div className="duo__say" style={{ "--say": "9em" } as React.CSSProperties} aria-live="polite">
        <p className="big">{bad.length ? "Now the proof breaks at the words that are struck out." : "The proof stands."}</p>
        <p>{says}</p>
      </div>
    </>
  );
}
