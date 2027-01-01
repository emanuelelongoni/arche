"use client";

import { Choose, kept } from "../kit";
import { raised } from "../fld-shared/raised";
import { up } from "../fld-shared/four";
import { LETTERS, stage, times } from "./words";
import "../alg-shared/small.css";

const GIVEN = [["aab", "aba"], ["abb", "ab"], ["abc", "cab"], ["ab", "ac"]];
const own = kept({ two: ["abca", "bcaa"] });
const counted = (w: string) => LETTERS.map((l, i) => [l, times(w)[i]] as const).filter(([, n]) => n).map(([l, n]) => (n > 1 ? `${l}${up(n)}` : l)).join("");
const which = (w: string) => `{${LETTERS.filter((l) => w.includes(l)).join(", ")}}`;

function Type() {
  const { two } = own.use();
  const put = (i: number, w: string) => own.set({ two: two.map((x, j) => (i === j ? w : x)) });
  return (
    <>
      <Choose names={GIVEN.map((g) => g.join(", "))} at={GIVEN.findIndex((g) => g.join() === two.join())} on={(i) => own.set({ two: GIVEN[i] })} label="Two words to begin with" />
      {two.map((w, i) => (
        <div key={i} className="keyrow" role="group" aria-label={`${i ? "Second" : "First"} word: ${w}`} style={{ alignItems: "center" }}>
          <span className="spelt">{w}</span>
          {LETTERS.map((l) => (
            <button key={l} type="button" disabled={w.length > 6} onClick={() => put(i, w + l)}>
              {l}
            </button>
          ))}
          <button type="button" disabled={w.length < 2} onClick={() => put(i, w.slice(0, -1))}>
            take back
          </button>
        </div>
      ))}
    </>
  );
}

/** Two words of the reader: at which of the three stages they become equal (`stages`), and the same as a law with letters for variables (`law`). */
export default function OwnWords({ show = "stages" }: { show?: "stages" | "law" }) {
  const { two } = own.use();
  const [u, v] = two;
  const s = stage(u, v);
  const [p, q] = [times(u), times(v)];
  const off = p.findIndex((n, i) => n !== q[i]);
  const lost = p.findIndex((n, i) => !n !== !q[i]);
  const rows = show === "stages" ? ["as words", "the order does not matter", "repetitions do not matter either"] : ["in all monoids", "in all commutative monoids", "in all semilattices"];
  const forms = [[u, v], [counted(u), counted(v)], [which(u), which(v)]];
  return (
    <>
      <p>{show === "stages" ? "Write two words of your own." : "Read your two words as the two sides of a law. The letters may be replaced by any elements."}</p>
      <Type />
      <div aria-live="polite">
        <div className="verdicts">
          {forms.map(([x, y], i) => [
            <span key={`${i}a`} style={{ fontSize: "1.1em" }} data-no={i < s || undefined}>
              {raised(x)} {i < s ? "≠" : "="} {raised(y)}
            </span>,
            <span key={`${i}b`}>{show === "stages" ? rows[i] : `${i < s ? "not " : ""}${rows[i]}`}</span>,
          ])}
        </div>
        {show === "stages" ? (
          <p>
            {
              [
                "They are the same word, so nothing had to be decided.",
                "They become equal as soon as the order does not matter. Each letter occurs equally often in both.",
                `They become equal only at the last step. Before it one sees that ${LETTERS[off]} occurs ${p[off]} times in one and ${q[off]} times in the other.`.replaceAll(" 1 times", " once").replaceAll(" 2 times", " twice"),
                `Nothing makes them equal: ${LETTERS[lost]} occurs in only one of them, and none of the decisions can change this.`,
              ][s]
            }
          </p>
        ) : (
          <p>
            {
              [
                "Both sides are the same, so this holds wherever it makes sense.",
                "In a free monoid the letters stand for themselves, and there the two sides are different words. In commutative monoids they cannot be told apart.",
                `To see that it fails, take the numbers with addition. Put 1 for ${LETTERS[off]} and 0 for every other letter. The two sides are ${p[off]} and ${q[off]}.`,
                `It fails already in {0, 1} with the smaller of two numbers. Put 0 for ${LETTERS[lost]} and 1 for every other letter: one side is 0, the other is 1.`,
              ][s]
            }
          </p>
        )}
        {show === "law" && s === 3 && <p>This small algebra is a commutative monoid too, with 1 as the neutral element. So the law fails in all three lines.</p>}
      </div>
    </>
  );
}
