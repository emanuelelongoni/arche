"use client";

import { useState } from "react";
import { ALL, generated, points } from "../top-nearness/family";
import { besides, into } from "./price";
import "../top-nearness/spaces.css";
import "./built.css";

const braces = (s: number) => `{${points(s).map((x) => x + 1).join(", ")}}`;
const NAMES = [0, 1, 2].flatMap((a) => [0, 1, 2].map((b): [number, number] => [a, b]));

/** The bargain of the opening on three points: the reader buys open sets, and sees which maps become continuous and which cease to be. */
export default function OwnPrice() {
  const [taken, take] = useState<number[]>([]);
  const open = generated(taken);
  const extra = besides(taken);
  const arrive = into(open);
  return (
    <>
      <p>
        Your set has the points 1, 2, 3, and ∅ and the whole are open in any case. Press a set to buy it. The other space is a lamp: its points are “off” and “on”, and its open sets are ∅, {"{on}"} and the whole.
      </p>
      <div className="cards" role="group" aria-label="Sets to buy">
        {[1, 2, 4, 3, 5, 6].map((s) => (
          <button key={s} type="button" aria-pressed={taken.includes(s)} data-comes={extra.includes(s) || undefined} onClick={() => take(taken.includes(s) ? taken.filter((t) => t !== s) : [...taken, s])}>
            {braces(s)}
          </button>
        ))}
      </div>
      <div className="duo duo--even price">
        <div>
          <p className="lab">out of your set, to the lamp</p>
          <p className="price__row" role="img" aria-label={`${open.length} of 8 maps are continuous`}>
            {[0, 1, 2, 4, 3, 5, 6, ALL].map((s) => (
              <i key={s} data-on={open.includes(s) || undefined} />
            ))}
          </p>
          <p>
            {open.length} of the 8 maps are continuous. The points that light the lamp have to form an open set.
          </p>
        </div>
        <div>
          <p className="lab">from the lamp into your set</p>
          <p className="price__row" role="img" aria-label={`${arrive.length} of 9 maps are continuous`}>
            {NAMES.map(([a, b]) => (
              <i key={`${a}${b}`} data-on={arrive.some(([c, d]) => c === a && d === b) || undefined} />
            ))}
          </p>
          <p>
            {arrive.length} of the 9 maps are continuous. Every open set around the place of “off” has to contain the place of “on”.
          </p>
        </div>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p className="big">{!taken.length ? "You have spent nothing." : arrive.length === 3 ? "You have paid with every arrival that moves." : extra.length ? `With these you have to take ${extra.map(braces).join(", ")} as well.` : "Nothing else comes with these."}</p>
        <p>
          {!taken.length
            ? "All maps in are continuous, and out go only the two that never change the lamp."
            : arrive.length === 3
              ? open.length === 8
                ? "Everything is open, and all maps out are continuous. The only maps in are those that send “off” and “on” to the same point."
                : `Only the maps that send “off” and “on” to the same point are left.`
              : "Unions and intersections of open sets are open. Buy one more set: the number on the left can only grow, and the number on the right can only shrink."}
        </p>
      </div>
    </>
  );
}
