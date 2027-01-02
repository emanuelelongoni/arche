"use client";

import { kept } from "../kit";
import { order } from "./decks";
import "./projective.css";

const own = kept({ n: 14 });
const ALL = Array.from({ length: 41 }, (_, i) => i + 2);

/** For each n up to 42: is there a deck with n + 1 pictures on each card, and how does one know? */
export default function WhichDecks() {
  const { n } = own.use();
  const o = order(n);
  return (
    <>
      <p>Touch a number n. Is there a deck with n + 1 pictures on each card?</p>
      <div className="duo">
        <div className="geo-decks" role="group" aria-label="The numbers from 2 to 42">
          {ALL.map((k) => {
            const v = order(k).verdict;
            return (
              <button key={k} type="button" aria-pressed={k === n} data-is={v} aria-label={`${k}, ${{ field: "yes", excluded: "no", computer: "no", open: "not known" }[v]}`} onClick={() => own.set({ n: k })}>
                {k}
              </button>
            );
          })}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          <p className="big">{o.verdict === "field" ? "Yes." : o.verdict === "open" ? "Nobody has found one." : "No."}</p>
          <p>
            It would {o.verdict === "field" ? "have, and has," : "have"} {o.cards} cards.{" "}
            {o.power
              ? `${n} is ${o.power.k === 1 ? "a prime number" : `a power of the prime number ${o.power.p}`}. So there is a field with ${n} elements, and it gives a deck.`
              : `${n} is no power of a prime. So no field gives a deck.`}
          </p>
          <p>
            {o.power
              ? ""
              : !o.asks
                ? `The remainder of ${n} after division by 4 is ${n % 4}. The theorem of Bruck and Ryser speaks only of the remainders 1 and 2, and so it says nothing.`
                : o.two
                  ? `The remainder of ${n} after division by 4 is ${n % 4}, but ${n} = ${o.two[0]}² + ${o.two[1]}². So the theorem of Bruck and Ryser does not exclude it.${o.verdict === "computer" ? " A computer has done so, by a search that had taken years." : ""}`
                  : `The remainder of ${n} after division by 4 is ${n % 4}, and ${n} is not a sum of two squares. So the theorem of Bruck and Ryser excludes the deck.`}
          </p>
        </div>
      </div>
      <p className="cap">Green: there is one. Orange: there is none.</p>
    </>
  );
}
