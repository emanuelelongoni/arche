"use client";

import { useState } from "react";
import { Choose, Scrub, kept } from "../kit";
import { and, upTo } from "../ring-quotient/integers";
import { recover, sums } from "./count";
import "../ring-quotient/cells.css";

/** The six faces of the reader's own die, and how many steps of finding it are done. Every change of the die begins again at step 0. */
const own = kept({ die: [2, 2, 3, 5, 5, 9], k: 0 });
const ORDINARY = [1, 2, 3, 4, 5, 6];
const DICE = { "2, 2, 3, 5, 5, 9": [2, 2, 3, 5, 5, 9], "an ordinary die": ORDINARY, "only fours": [4, 4, 4, 4, 4, 4], "only 1 and 9": [1, 1, 1, 9, 9, 9] };
const sorted = (d: number[]) => [...d].sort((a, b) => a - b);
const cases = (n: number) => (n === 1 ? "1 case" : `${n} cases`);

const Mine = () => {
  const { die } = own.use();
  const put = (d: number[]) => own.set({ die: d, k: 0 });
  return (
    <>
      <p>
        Your own die shows{" "}
        {die.map((f, i) => (
          <span key={i} style={{ whiteSpace: i === 5 ? "nowrap" : undefined }}>
            {i ? (i === 5 ? " and " : ", ") : ""}
            <Scrub value={f} min={1} max={9} label={`Face ${i + 1} of your die`} on={(v) => put(die.map((g, j) => (j === i ? v : g)))} />
            {i === 5 && "."}
          </span>
        ))}
      </p>
      <Choose names={Object.keys(DICE)} at={Object.values(DICE).findIndex((d) => `${sorted(d)}` === `${sorted(die)}`)} on={(i) => put(Object.values(DICE)[i])} label="A die to begin with" />
    </>
  );
};

/** Only the sums are told, and the die is found from them, the largest sum first. */
function Recover() {
  const { die, k } = own.use();
  const go = (step: number) => own.set({ k: step });
  const told = sums(ORDINARY, die);
  const steps = recover(told);
  const left = k ? steps[k - 1].left : told;
  const [last, next] = [steps[k - 1], steps[k]];
  const found = steps.slice(0, k).flatMap((s) => Array(s.cases).fill(s.face));
  return (
    <>
      <Mine />
      <div className="places" style={{ "--n": 14, "--few": 7 } as React.CSSProperties}>
        {upTo(14).map((i) => {
          const c = left[i + 2] ?? 0;
          return (
            <span key={i} data-on={!c ? "none" : next && i + 2 === next.sum ? "full" : next && i + 2 > next.sum - 6 ? "part" : undefined}>
              <span>
                <small>{i + 2}</small>
                {c}
              </span>
            </span>
          );
        })}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "10em" } as React.CSSProperties}>
        <p>{k ? `Found so far: ${and(sorted(found))}.` : "I throw it with an ordinary die, and this row is all that I am told: under each sum the number of cases, 36 in all."}</p>
        {next ? (
          <p className="big">
            The largest sum {k ? "that is left" : ""} is {next.sum}, in {cases(next.cases)}. So {next.face} stands on {next.cases === 1 ? "one face" : `${next.cases} faces`}.
          </p>
        ) : (
          <p className="big">Nothing is left, and I know the six numbers on your die.</p>
        )}
        {next && (
          <p>
            Together with the ordinary die {next.cases === 1 ? "this face gives" : "these faces give"} each sum from {next.face + 1} to {next.sum} in {cases(next.cases)}. Take these away.
          </p>
        )}
        {!next && <p>{steps.length === 1 ? "One step was enough, since all faces show the same number." : `It took ${steps.length} steps, one for each different number on the die. Each time nothing else could have made the largest sum. So the row that I was told at the beginning belongs to these numbers only. On which face each of them stands it does not say.`}</p>}
      </div>
      <p className="hands__acts">
        {next && (
          <button type="button" className="drill__link" onClick={() => go(k + 1)}>
            Take them away
          </button>
        )}
        {last && (
          <button type="button" className="drill__link" onClick={() => go(0)}>
            Begin again
          </button>
        )}
      </p>
    </>
  );
}

const KNOWN = [ORDINARY, [1, 2, 3, 3, 5, 5], [2, 4, 4, 5, 6, 6], [2, 2, 4, 5, 5, 5], [1, 1, 3, 3, 5, 5]];
/** Only the number of even sums is told. It says nothing exactly if the known die has as many even faces as odd ones. */
function Parity() {
  const { die } = own.use();
  const [at, set] = useState(0);
  const known = KNOWN[at];
  const even = known.filter((f) => f % 2 === 0).length;
  const mine = die.filter((f) => f % 2 === 0).length;
  const told = even * mine + (6 - even) * (6 - mine);
  return (
    <>
      <Mine />
      <p>The other die is known. We see all the sums here, but I am told only how many of them are even. Choose the known die:</p>
      <Choose names={KNOWN.map((d) => d.join(" "))} at={at} on={set} label="The known die" />
      <div className="places" style={{ "--n": 7 } as React.CSSProperties}>
        <span className="places__name">+</span>
        {die.map((f, i) => (
          <span key={i} className="places__name">
            {f}
          </span>
        ))}
        {known.map((g, j) => [
          <span key={j} className="places__name">
            {g}
          </span>,
          ...die.map((f, i) => (
            <span key={`${j} ${i}`} data-on={(f + g) % 2 ? undefined : "full"}>
              {f + g}
            </span>
          )),
        ])}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">
          {told} of the 36 sums are even.{even === 3 ? " This tells me nothing." : ""}
        </p>
        <p>
          {even === 3
            ? "The known die has three even faces and three odd ones. So in each column three sums are even, whatever stands above it. Change your die: the number stays 18."
            : `The known die has ${even || "no"} even ${even === 1 ? "face" : "faces"}. So a column has ${even} even ${even === 1 ? "sum" : "sums"} under an even face of yours, and ${6 - even} under an odd one. Only with ${mine || "no"} even ${mine === 1 ? "face" : "faces"} on your die are there ${told} in all. That much I learn, but not which numbers they are.`}
        </p>
      </div>
    </>
  );
}

/** The reader's own die, thrown with a known one: found from all sums (`recover`), or hidden when only even and odd are told (`parity`). */
export default function Dice({ show = "recover" }: { show?: "recover" | "parity" }) {
  return show === "parity" ? <Parity /> : <Recover />;
}
