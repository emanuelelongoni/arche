"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { MODELS, next } from "./groups";
import "./presentations.css";

const EIGHT = [0, 1].flatMap((q) => [0, 1, 2, 3].map((p): [number, number] => [p, q]));
const word = ([p, q]: [number, number]) => (["", "i", "i²", "i³"][p] + (q ? "j" : "") || "e");
const START: [number, number] = [0, 0];

/** The reader writes words from i, j, k. From above they fall into eight sorts, and a model shows how many of these are different. */
export default function Jaws() {
  const [model, setModel] = useState(0);
  const [w, setW] = useState("");
  const [seen, setSeen] = useState<string[]>(["0,0"]);
  const at = [...w].reduce((s, c) => next(s, c as "i" | "j" | "k"), START);
  const add = (c: "i" | "j" | "k") => {
    if (w.length >= 12) return;
    const to = next(at, c);
    setW(w + c);
    setSeen((s) => (s.includes(String(to)) ? s : [...s, String(to)]));
  };
  const { at: val } = MODELS[model];
  const low = new Set(EIGHT.map(([p, q]) => val(p, q))).size;
  return (
    <>
      <p>
        Write a word. The four equal expressions <i>i</i>² = <i>j</i>² = <i>k</i>² = <i>ijk</i> are enough to bring it into the form <i>i</i> to a power, followed by <i>j</i> or not. Then choose a group in which the line holds. The table shows the words that you have met, a dot stands for one that is missing.
      </p>
      <div className="choose">
        {(["i", "j", "k"] as const).map((c) => (
          <button key={c} type="button" onClick={() => add(c)} aria-label={`Write ${c}`}>
            <i>{c}</i>
          </button>
        ))}
        <button type="button" onClick={() => setW("")}>
          Begin again
        </button>
      </div>
      <p className="big" aria-live="polite">
        <i>{w || "e"}</i>
        {w && word(at) !== w && (
          <>
            {" = "}
            <i>{word(at)}</i>
          </>
        )}
      </p>
      <Choose names={MODELS.map((m) => m.name)} at={model} on={setModel} label="The model" />
      <table className="rows rows--wide">
        <thead>
          <tr>
            <th scope="row">word</th>
            {EIGHT.map((x) => (
              <th key={String(x)} scope="col" className={String(x) === String(at) ? "new" : ""}>
                {seen.includes(String(x)) ? <i>{word(x)}</i> : "·"}
              </th>
            ))}
          </tr>
        </thead>
        <tbody>
          <tr>
            <th scope="row">value</th>
            {EIGHT.map((x) => (
              <td key={String(x)} className={val(...x) === val(...at) ? "new" : ""}>
                {seen.includes(String(x)) ? val(...x) : ""}
              </td>
            ))}
          </tr>
        </tbody>
      </table>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">
          At most 8 elements, by the calculation. At least {low}, by this model.
        </p>
        <p>
          {low === 8
            ? "The two numbers meet. So the largest group that three such elements generate has exactly eight elements."
            : `The jaws are still open. The model gives the same value to words that the calculation has not made equal. Either the calculation has missed something, or this model is too small.`}
          {seen.length < 8 && ` You have met ${seen.length} of the eight words.`}
        </p>
      </div>
    </>
  );
}
