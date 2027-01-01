"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { LISTS, settled, upTo } from "./counting";
import "./settle.css";

const NAMES = ["0.9, 0.99, …", "1, 1.4, 1.41, …", "−1, ½, −⅓, ¼, …", "1, 1 + ½, 1 + ½ + ⅓, …", "1, 0, 1, 0, …"];
const SPAN: [number, number][] = [
  [0.88, 1.01],
  [0.95, 1.5],
  [-1.05, 0.55],
  [0.9, 4.1],
  [-0.1, 1.1],
];
const COUNT = 30;

/** You name ε, and the page looks for a place. If the list does not settle, you name the place, and the page finds two members after it. */
export default function Settle() {
  const [{ list, e, from }, set] = useState({ list: 2, e: 5, from: 10 });
  const { at, tail } = LISTS[list];
  const N = settled(list, e);
  const [lo, hi] = SPAN[list];
  const X = (n: number) => 20 + n * 28;
  const Y = (v: number) => 20 + ((hi - v) / (hi - lo)) * 220;
  // Two members after the named place that stay apart.
  const far = list === 3 ? [from, 2 * from] : [from, from + 1];
  const [low, high] = N ? [Math.min(at(N), at(N + 1), list < 2 ? at(N) + tail(N) : at(N + 1)), Math.max(at(N), at(N + 1), list < 2 ? at(N) + tail(N) : at(N + 1))] : [0, 0];
  const eps = (
    <>
      ε = <Scrub value={e} min={2} max={14} label="One divided by ε" show={(v) => `1⁄${v}`} on={(v) => set({ list, e: v, from })} />
    </>
  );
  return (
    <>
      <Choose names={NAMES} at={list} on={(i) => set({ list: i, e, from })} label="A list" />
      <p>
        {N ? (
          <>You name {eps}, and the list has to name a place.</>
        ) : (
          <>
            For this list you may name a place, N = <Scrub value={from} min={1} max={15} label="The place N" on={(v) => set({ list, e, from: v })} />, and take {eps}.
          </>
        )}
      </p>
      <svg viewBox="0 0 880 260" className="art settle" role="img" aria-label={N ? `From place ${N} on all members lie in a narrow strip` : `The members ${far.join(" and ")} are far apart`}>
        {N > 0 && <rect x={X(N) - 14} width={880 - X(N) + 14} y={Y(high) - 8} height={Y(low) - Y(high) + 16} rx={8} className="strip" />}
        {!N && <path className="between" d={`M${X(far[0])} ${Y(at(far[0]))}H${X(far[1])}V${Y(at(far[1]))}`} />}
        {upTo(COUNT).map((i) => (
          <circle key={i} cx={X(i + 1)} cy={Math.round(Y(at(i + 1)) * 100) / 100} r={6} data-in={(N > 0 && i + 1 >= N) || (!N && far.includes(i + 1)) || undefined} />
        ))}
      </svg>
      <div className="duo__say" style={{ "--say": "8em" } as React.CSSProperties} aria-live="polite">
        <p className="big">{N ? `From N = ${N} on, any two members differ by less than 1⁄${e}.` : `The members number ${far[0]} and ${far[1]} differ by ${dec(Math.abs(at(far[0]) - at(far[1])))}.`}</p>
        <p>
          {N
            ? `${N > 1 ? `From ${N - 1} on this would be false. ` : ""}Whatever ε you name, there is such a place. This is what "settles" means.`
            : list === 3
              ? `${from >= e ? `From N on each step is smaller than 1⁄${e}, and still these two are far apart.` : "The steps become as small as you like."} Wherever you begin, twice as far out the list has gone on by at least a half.`
              : "They are neighbours, and one of them is 0 and the other 1. No place is late enough."}
        </p>
      </div>
    </>
  );
}
