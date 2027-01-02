"use client";

import { Choose, Scrub, kept } from "../kit";
import { count, list } from "../grp-permutations/draw";
import { holds, named, orders, pairs, times, type Pair, type Rule } from "./pairs";
import "./pairs.css";

/** The reader's two wishes: whether t turns the sign, and what two t leave behind. `c` is another representative of t. */
const own = kept<Rule & { c: number }>({ n: 3, sign: true, m: 1, c: 0 });
/** Further down the table is one of a group, to begin with that of the last question. */
const made = kept<Rule & { c: number }>({ n: 4, sign: true, m: 2, c: 1 });
const say = ([a, x]: Pair) => `(${a}, ${x ? "t" : "e"})`;
const short = ([a, x]: Pair) => `${a}${x ? "′" : ""}`;

/** The table of all products, and what it is (`wishes`). Further down: which group, and another choice of t (`choice`). */
export default function OwnTable({ show = "wishes" }: { show?: "wishes" | "choice" }) {
  const mine = show === "wishes" ? own : made;
  const s = mine.use();
  const { n, sign, m } = s;
  const c = s.c % n;
  const all = pairs(n);
  const good = holds(s);
  const u: Pair = [0, 1];
  const uu = times(s, u, u);
  const [left, right] = [times(s, uu, u), times(s, u, uu)];
  const r: Pair = [c, 1];
  return (
    <>
      <p>
        {show === "wishes" ? "Remainders" : "Again remainders"} modulo <Scrub value={n} min={1} max={6} px={26} label="Modulo" on={(v) => mine.set({ n: v, m: m % v })} />, and two <i>t</i> leave behind <Scrub value={m} min={0} max={n - 1} px={26} label="What two t leave behind" on={(v) => mine.set({ m: v })} />.
        {show === "choice" && (
          <>
            {" "}
            Take (<Scrub value={c} min={0} max={n - 1} px={26} label="Another representative" on={(v) => mine.set({ c: v })} />, t) in place of (0, t).
          </>
        )}
      </p>
      <Choose names={["t turns the sign", "t does nothing"]} at={sign ? 0 : 1} on={(i) => mine.set({ sign: !i })} label="What t does to a remainder that it passes" />
      <div className="duo">
        <div className="pairs" role="img" aria-label="The table of all products" style={{ "--n": 2 * n + 1 } as React.CSSProperties}>
          <span data-head="" />
          {all.map((g) => (
            <span key={short(g)} data-head="">
              {short(g)}
            </span>
          ))}
          {all.map((g) => [
            <span key={short(g)} data-head="">
              {short(g)}
            </span>,
            ...all.map((h) => {
              const x = times(s, g, h);
              return (
                <span key={`${short(g)} ${short(h)}`} data-t={x[1] || undefined}>
                  {short(x)}
                </span>
              );
            }),
          ])}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          {show === "wishes" || !good ? (
            <>
              <p className="big">{good ? "The brackets agree: a group." : "Not a group."}</p>
              <p>
                With <i>u</i> = (0, t) one gets (<i>uu</i>)<i>u</i> = {say(left)} and <i>u</i>(<i>uu</i>) = {say(right)}.
              </p>
              <p>{sign ? (good ? (m ? `${m} is its own negative modulo ${n}, so it may pass t.` : "Nothing is left behind, so nothing can turn its sign.") : `${m} would have to be equal to −${m} = ${(n - m) % n} modulo ${n}. Still each row and each column contains everything once.`) : "What is left behind passes t unchanged. So every number will do."}</p>
            </>
          ) : (
            <>
              <p className="big">This is {named(s)}.</p>
              <p>
                {[...orders(s)].map(([o, k]) => `${count(k, "element")} of order ${o}`).join(", ")}.
              </p>
              <p>
                The square of ({c}, t) is {say(times(s, r, r))}.{" "}
                {sign && n > 2 ? `Whichever representative you take, it is (${m}, e).` : n === 1 ? "There is no other representative." : `As you change the representative it runs through ${list([...new Set(all.slice(0, n).map(([a]) => (2 * a + m) % n))].sort((a, b) => a - b).map((a) => `(${a}, e)`))}.`}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
