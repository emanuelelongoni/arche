"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { count, list } from "../grp-permutations/draw";
import { factorial } from "../grp-permutations/perm";
import { selections } from "./count";
import "./tally.css";

/** All words, sorted by what is left if their order is forgotten. */
export default function Cups() {
  const [{ n, k, twice }, set] = useState({ n: 3, k: 3, twice: true });
  const sorts = selections(n, k, twice);
  const [words, whole] = [sorts.flat().length, factorial(k)];
  const sizes = [...new Set(sorts.map((s) => s.length))].sort((a, b) => a - b);
  const part = words / whole;
  return (
    <>
      <p>
        <Scrub value={k} min={1} max={3} px={30} label="How many letters are taken" on={(v) => set({ n, k: v, twice })} /> {k === 1 ? "letter" : "letters"} from <Scrub value={n} min={1} max={4} px={30} label="How many letters there are" on={(v) => set({ n: v, k, twice })} />.
      </p>
      <Choose names={["a letter may come twice", "each at most once"]} at={twice ? 0 : 1} on={(i) => set({ n, k, twice: !i })} label="May a letter be taken twice?" />
      <div className="sorts" role="img" aria-label={`${words} words in ${sorts.length} groups`} style={{ minHeight: "8.5em", alignContent: "flex-start" }}>
        {sorts.map((s) => (
          <span key={s[0]} className={s.length < whole ? "sorts__few" : ""}>
            {s.join(" ")}
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          {words ? `${count(words, "word")}, ${count(sorts.length, "selection")}.` : "No word at all."}
        </p>
        <p>
          {!words
            ? `One cannot take ${k} different letters from ${n}. And ${0} / ${whole} = 0 is right.`
            : sizes.length === 1 && sizes[0] === whole
              ? `Every group has ${count(whole, "word")}, so one may divide: ${words} / ${whole} = ${part}.`
              : `The groups have ${sizes.length === 1 ? "only one word" : `${list(sizes)} words`}. If one divides ${words} by ${whole}, one gets ${Number.isInteger(part) ? part : `${Math.floor(part) || ""}${["", "⅙", "⅓", "½", "⅔", "⅚"][Math.round((part % 1) * 6)]}`}, and this is wrong.`}
        </p>
      </div>
    </>
  );
}
