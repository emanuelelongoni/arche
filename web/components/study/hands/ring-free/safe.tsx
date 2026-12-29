"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { and, upTo, valueAt } from "../ring-quotient/integers";
import { fitting } from "./count";
import "../ring-quotient/cells.css";

/** A secret hour shared among five people: how many choices of b and c are left for each possible secret. We see everything here. The counts use only the numbers and the values of the chosen people. With one person there are 11 choices for each secret, one b for each c. */
export default function Safe() {
  const [p, set] = useState([7, 4, 9]);
  const [who, come] = useState([1, 4]);
  const share = (x: number) => valueAt(p, x, 11);
  const left = fitting(who.map((x) => [x, share(x)]));
  const known = left.filter((c) => c).length === 1;
  const NAMES = ["The secret s", "The first lot b", "The second lot c"];
  return (
    <>
      <p>
        My secret is <i>s</i> = <Scrub value={p[0]} min={0} max={10} label={NAMES[0]} on={(v) => set([v, p[1], p[2]])} />. Let the lots be <i>b</i> = <Scrub value={p[1]} min={0} max={10} label={NAMES[1]} on={(v) => set([p[0], v, p[2]])} /> and <i>c</i> ={" "}
        <Scrub value={p[2]} min={0} max={10} label={NAMES[2]} on={(v) => set([p[0], p[1], v])} />. Press the people who come together:
      </p>
      <div className="places" style={{ "--n": 5 } as React.CSSProperties}>
        {[1, 2, 3, 4, 5].map((x) => (
          <button key={x} type="button" aria-pressed={who.includes(x)} aria-label={`Person ${x}, who was told ${share(x)}`} data-on={who.includes(x) ? "full" : undefined} onClick={() => come(who.includes(x) ? who.filter((y) => y !== x) : [...who, x].sort())}>
            <span>
              <small>person {x}</small>
              {who.includes(x) ? share(x) : "?"}
            </span>
          </button>
        ))}
      </div>
      <p>We see the whole game. In it everybody knows who has which number, but each person is told only their own value. Under each hour: with how many pairs of lots it could be the secret, for the people who have come.</p>
      <div className="places" style={{ "--n": 11, "--few": 6 } as React.CSSProperties}>
        {left.map((c, t) => (
          <span key={t} data-on={c ? "part" : "none"}>
            <span>
              <small>{t}</small>
              {c}
            </span>
          </span>
        ))}
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p className="big">{known ? `They open the safe: the secret is ${p[0]}.` : who.length ? `${who.length === 1 ? "One person learns" : "Two people learn"} nothing about the secret.` : "Nobody has come yet."}</p>
        <p>
          {known
            ? `Only one polynomial of degree at most 2 has the values told to ${and(who.slice(0, 3))} at these places.${who.length > 3 ? " Whoever comes in addition is not needed." : ""}`
            : who.length
              ? `Every hour is still possible, and in equally many ways. So if each pair of lots has the same chance, whatever the secret is, what they were told is no reason to change their mind about it. ${who.length === 2 ? "Let a third one come." : "Let another one come."}`
              : "For each hour there are 11 · 11 pairs of lots."}
        </p>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" onClick={() => set([p[0], Math.floor(Math.random() * 11), Math.floor(Math.random() * 11)])}>
          Draw the lots again
        </button>
      </p>
    </>
  );
}
