"use client";

import type { KeyboardEvent } from "react";
import { Choose, kept } from "../kit";
import { names, swap, toggle, torn, type Pair, type Rest, type Socks } from "./swaps";
import "./own-set.css";

const N = 7;
const row = (f: (i: number) => Pair) => Array.from({ length: N }, (_, i) => f(i));
const GIVEN: ({ name: string } & Socks)[] = [
  { name: "a few socks", pairs: row((i) => [i === 1 || i === 4, i === 4 || i === 5]), rest: "none" },
  { name: "all socks", pairs: row(() => [true, true]), rest: "both" },
  { name: "one from each pair", pairs: row((i) => [i % 3 !== 1, i % 3 === 1]), rest: "one" },
];
const RESTS: Rest[] = ["none", "both", "one"];
/** `last` is the pair swapped last, as long as the reader has not changed the set since. */
const own = kept<Socks & { last: number | null }>({ pairs: GIVEN[0].pairs, rest: "none", last: null });

const [STEP, UP, LOW] = [80, 58, 138];
const at = (i: number) => 42 + STEP * i;
const SOCK = "M-9 -27H8V-2C8 3 11 6 15 9C22 14 20 26 10 26C1 26 -9 17 -9 6Z";
const press = (act: () => void) => ({
  role: "button",
  tabIndex: 0,
  onClick: act,
  onKeyDown: (e: KeyboardEvent) => {
    if (e.key !== "Enter" && e.key !== " ") return;
    e.preventDefault();
    act();
  },
});
const list = (o: number[]) => (o.length < 2 ? o.join("") : `${o.slice(0, -1).join(", ")} and ${o.at(-1)}`);

/** A set of socks from an endless row of pairs. A swap changes it, or does not; the pairs where it does need a name. */
export default function OwnSet() {
  const { pairs, rest, last } = own.use();
  const need = names({ pairs, rest });
  const far: Pair = [rest !== "none", rest === "both"];
  const changed = last !== null && torn(pairs).includes(last);
  return (
    <>
      <p>Touch a sock to take it into your set or to put it back. The arrows below a pair swap its two socks.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.rest === rest && `${g.pairs}` === `${pairs}`)} on={(i) => own.set({ pairs: GIVEN[i].pairs, rest: GIVEN[i].rest, last: null })} label="A set to begin with" />
      <svg viewBox="0 -14 680 260" className="art" role="group" aria-label="The first seven pairs of socks">
        {pairs.map((p, i) => (
          <g key={i} transform={`translate(${at(i)} 0)`}>
            <rect className={p[0] === p[1] ? "so-bag" : "so-bag so-bag--torn"} x={-33} y={16} width={66} height={164} rx={30} />
            <text y={4} className="cap">
              {i}
            </text>
            {([0, 1] as const).map((side) => (
              <g key={side} className="so-take" transform={`translate(-3 ${side ? LOW : UP})`} {...press(() => own.set({ pairs: toggle(pairs, i, side), last: null }))} aria-pressed={p[side]} aria-label={`The ${side ? "lower" : "upper"} sock of pair ${i}`}>
                <rect x={-30} y={-40} width={66} height={80} className="hit" />
                <path d={SOCK} className={p[side] ? "so-sock so-sock--in" : "so-sock"} />
              </g>
            ))}
            <g className="so-swap" transform="translate(0 210)" {...press(() => own.set({ pairs: swap(pairs, i), last: i }))} aria-label={`Swap pair ${i}`}>
              <rect x={-33} y={-20} width={66} height={40} rx={20} />
              <path d="M-6 9V-9M-11 -4L-6 -9L-1 -4M6 -9V9M1 4L6 9L11 4" />
            </g>
          </g>
        ))}
        <g className="so-far" transform={`translate(${at(N)} 0)`}>
          <rect className={rest === "one" ? "so-bag so-bag--torn" : "so-bag"} x={-33} y={16} width={66} height={164} rx={30} />
          {far.map((on, side) => (
            <path key={side} d={SOCK} transform={`translate(-3 ${side ? LOW : UP})`} className={on ? "so-sock so-sock--in" : "so-sock"} />
          ))}
          <text y={218} className="cap">
            …
          </text>
        </g>
      </svg>
      <p className="lab">From every further pair:</p>
      <Choose names={["no sock", "both socks", "one sock"]} at={RESTS.indexOf(rest)} on={(i) => own.set({ rest: RESTS[i], last: null })} label="From every further pair" />
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        {last !== null && <p>{changed ? `Pair ${last} is swapped. This is another set: one sock has left it, and its partner has come in.` : `Pair ${last} is swapped. It is still the same set.`}</p>}
        <p className="big">{!need ? "No finite number of names is enough." : need.length ? `Names are needed in ${need.length === 1 ? "one pair" : `${need.length} pairs`}.` : "No name is needed."}</p>
        <p>
          {!need
            ? "However many socks you name, there is a further pair without a name. Your set has one of its two socks, and a swap there makes another set of it."
            : need.length
              ? `Name a sock of ${need.length === 1 ? "pair" : "each of the pairs"} ${list(need)}. No swap of the other pairs changes your set.`
              : "No swap changes your set."}
        </p>
      </div>
    </>
  );
}
