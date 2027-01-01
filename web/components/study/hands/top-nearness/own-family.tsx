"use client";

import { Choose, kept } from "../kit";
import { ALL, fault, generated, meets, points, unions } from "./family";
import "./spaces.css";

/** The members that the reader has chosen: subsets of {1, 2, 3}, as in ./family. */
const own = kept({ family: [3, 6] });
const GIVEN = [
  { name: "the example", family: [3, 6] },
  { name: "single points", family: [1, 2, 4] },
  { name: "a row", family: [1, 3, 7] },
  { name: "all pairs", family: [3, 5, 6] },
];
const MEMBERS = [1, 2, 4, 3, 5, 6, 7];
const braces = (s: number) => (s === 0 ? "∅" : s === ALL ? "X" : `{${points(s).map((x) => x + 1).join(", ")}}`);
const key = (f: number[]) => [...f].sort().join();

/** A family of subsets of three points: is it a base (`base`), and which topology does it generate (`generated`)? */
export default function OwnFamily({ show = "base" }: { show?: "base" | "generated" }) {
  const { family } = own.use();
  const bad = fault(family);
  const open = show === "base" ? unions(family) : generated(family);
  const added = meets(family).filter((s) => !family.includes(s) && s !== ALL);
  return (
    <>
      <p>{show === "base" ? "Choose your own family of subsets of X = {1, 2, 3}. Press a set to take it in or to leave it out." : "Your family again. Now whatever is missing is added."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => key(g.family) === key(family))} on={(i) => own.set({ family: GIVEN[i].family })} label="A family to begin with" />
      <div className="cards" role="group" aria-label="Your family">
        {MEMBERS.map((s) => (
          <button key={s} type="button" aria-pressed={family.includes(s)} onClick={() => own.set({ family: family.includes(s) ? family.filter((t) => t !== s) : [...family, s] })}>
            {s === ALL ? "{1, 2, 3}" : braces(s)}
          </button>
        ))}
      </div>
      <p className="lab">{show === "base" ? "All unions of members" : "The topology that it generates"}</p>
      <div className="cards" role="img" aria-label={open.map(braces).join(", ")}>
        {open.map((s) => (
          <span key={s} data-new={(show === "generated" && !unions(family).includes(s)) || undefined}>
            {braces(s)}
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "5.5em" } as React.CSSProperties}>
        {show === "base" ? (
          <>
            <p className="big">{bad ? "Your family is no base of a topology." : "Your family is a base. These unions are the open sets."}</p>
            <p>
              {!bad
                ? "Every point lies in a member, and in each intersection every point has room."
                : bad.kind === "uncovered"
                  ? `The point ${bad.x + 1} lies in no member. So X is not a union of members.`
                  : `The point ${bad.x + 1} lies in ${braces(bad.a)} and in ${braces(bad.b)}. No member around ${bad.x + 1} fits into the intersection ${braces(bad.a & bad.b)}.`}
            </p>
          </>
        ) : (
          <>
            <p className="big">
              {added.length ? `${added.length === 1 ? "One intersection" : `${added.length} intersections`} had to be added: ${added.map(braces).join(", ")}.` : family.length ? "No intersection was missing." : "Nothing is asked to be open."}
            </p>
            <p>
              {open.length} open sets{bad ? "" : ", the unions that you had before"}. {bad && "The coloured ones are no unions of members. "}Every topology in which your sets are open has at least these.
            </p>
          </>
        )}
      </div>
    </>
  );
}
