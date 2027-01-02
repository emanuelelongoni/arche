"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { Say, about } from "../prob-shared/parts";
import { quotient, repaired, seen, type Shares } from "./study";

const GIVEN: { name: string; s: Shares }[] = [
  { name: "asked at the gate", s: [100, 100, 3, 1] },
  { name: "the study of the text", s: [100, 100, 1, 1] },
  { name: "half of the ill", s: [50, 50, 4, 4] },
  { name: "two errors that cancel", s: [100, 50, 4, 2] },
  { name: "nobody healthy with dust", s: [100, 100, 0, 2] },
];
const count = (x: number) => (Number.isInteger(Math.round(x * 100) / 100) ? dec(x, 0) : dec(x, 1));

/** Which part of each of the four groups a study asks, and what becomes of the quotient of the odds. */
export default function OwnStudy() {
  const [s, put] = useState<Shares>(GIVEN[0].s);
  const [a, b, c, d] = seen(s);
  const q = quotient(s);
  const change = (i: number, v: number) => put(s.map((x, j) => (j === i ? v : x)) as Shares);
  const part = (i: number, name: string) => <Scrub value={s[i]} min={0} max={i < 2 ? 100 : 10} step={i < 2 ? 10 : 1} px={i < 2 ? 16 : 24} label={name} on={(v) => change(i, v)} />;
  const one = s[0] === s[1] && s[2] === s[3];
  return (
    <>
      <p>
        You plan the study. Of the ill you ask {part(0, "Per cent of the ill with dust")} per cent of those with dust and {part(1, "Per cent of the ill without dust")} per cent of those without. Of every 9999 healthy persons with dust you ask {part(2, "Of 9999 healthy persons with dust")}, and of every 9999 healthy persons without dust {part(3, "Of 9999 healthy persons without dust")}.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.s.join() === s.join())} on={(i) => put(GIVEN[i].s)} label="A study to begin with" />
      <div className="duo">
        <div>
          <div className="pb-table" style={{ "--n": 4 } as React.CSSProperties}>
            <span data-row="">your study</span>
            <span data-head="">ill</span>
            <span data-head="">healthy</span>
            <span data-head="">odds</span>
            <span data-row="">dust</span>
            <span>{count(a)}</span>
            <span>{count(c)}</span>
            <span style={{ whiteSpace: "nowrap" }}>{c && a ? `${count(a)} : ${count(c)}` : "–"}</span>
            <span data-row="">no dust</span>
            <span>{count(b)}</span>
            <span>{count(d)}</span>
            <span style={{ whiteSpace: "nowrap" }}>{d && b ? `${count(b)} : ${count(d)}` : "–"}</span>
          </div>
          <p className="lab">These are the numbers that one expects on average. In the country the odds are 60 : 299970 and 40 : 699930, and their quotient is exactly 3.5.</p>
        </div>
        <Say tall={9.2} narrow={13.9}>
          {q === null ? (
            <>
              <p className="big">One cell is empty, and no quotient is left.</p>
              <p>{s.every((x) => !x) ? "You ask nobody." : "Persons who are never asked cannot be brought back by any factor."}</p>
            </>
          ) : (
            <>
              <p className="big">
                The quotient of the odds is {about(q)}
                {repaired(s) ? ", as in the country." : ", and not 3.5."}
              </p>
              <p>
                {one
                  ? "You choose by the illness alone. All odds are multiplied by one number, and it cancels."
                  : repaired(s)
                    ? "You choose by the dust too, but by the same factor among the ill and among the healthy. It cancels."
                    : `The odds with dust were multiplied by ${about((s[0] * 99.99) / s[2], 0)}, and those without by ${about((s[1] * 99.99) / s[3], 0)}. No single number repairs both.`}
              </p>
            </>
          )}
        </Say>
      </div>
    </>
  );
}
