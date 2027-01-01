"use client";

import { Scrub, signed } from "../kit";
import { whole } from "../lin-shared/parts";
import { pond } from "./own";

const YEARS = 7;
const rest = (n: number) => (n < 0 ? `− ${-n}` : `+ ${n}`);

/** The reader's own pond, compared with the list that stands still (`own`), or with any other list of the same pond (`first`). */
export default function Pond({ show = "own" }: { show?: "own" | "first" }) {
  const { start, caught, first } = pond.use();
  const base = show === "own" ? caught : first;
  const c = start - base;
  // Every list of this pond is caught + d·2ⁿ, where d is the difference at the beginning.
  const list = (from: number) => Array.from({ length: YEARS + 1 }, (_, n) => caught + (from - caught) * 2 ** n);
  const [mine, other] = [list(start), list(base)];
  const dry = mine.findIndex((v) => v <= 0);
  const X = (n: number) => 70 + n * 118;
  // The list that stands still lies low, high or in the middle, according to where the others go.
  const [up, down] = [start, base].reduce(([u, d], v) => [u || v > caught, d || v < caught], [false, false]);
  const [mid, top] = up && down ? [160, 145] : down ? [24, 280] : [298, 280];
  const Y = (v: number) => mid - Math.max(-top, Math.min(top, ((v - caught) / 420) * top));
  const line = (l: number[]) => {
    const pts: string[] = [];
    // A line stops where it leaves the picture.
    for (let n = 0; n <= YEARS; n++) {
      const v = l[n];
      if (n && Math.abs(l[n - 1] - caught) >= 420) break;
      const over = n && Math.abs(v - caught) > 420;
      const t = over ? (420 - Math.abs(l[n - 1] - caught)) / (Math.abs(v - caught) - Math.abs(l[n - 1] - caught)) : 1;
      pts.push(`${n ? X(n - 1 + t) : X(0)} ${Y(v)}`);
      if (over) break;
    }
    return `M${pts.join("L")}`;
  };
  const seen = (l: number[]) => l.map((v, n) => ({ v, n })).filter(({ v }) => Math.abs(v - caught) <= 420);
  const pull = (value: number, label: string, on: (v: number) => void, [min, max] = [90, 110]) => <Scrub value={value} min={min} max={max} label={label} on={on} />;
  return (
    <>
      <p>
        {show === "own" ? "In your pond there are" : "Your pond again, with"} {pull(start, "Fish today", (v) => pond.set({ start: v }))} fish today. They double every year, and then {pull(caught, "Fish caught each year", (v) => pond.set({ caught: v }))} are caught.
        {show === "first" && (
          <>
            {" "}
            The list with which you compare begins with {pull(first, "The first solution begins with", (v) => pond.set({ first: v }))}.
          </>
        )}
      </p>
      <svg viewBox="0 0 960 356" className="art" role="img" aria-label={`Your list: ${mine.map(signed).join(", ")}. The other list: ${other.map(signed).join(", ")}`}>
        <path d={line(other)} className={show === "own" ? "goal" : "hop hop-b"} />
        <path d={line(mine)} className="hop hop-a" />
        {show === "first" && seen(other).map(({ v, n }) => <circle key={n} cx={X(n)} cy={Y(v)} r={6} className="dot-b" />)}
        {seen(mine).map(({ v, n }) => (
          <g key={n}>
            {n < 6 && c !== 0 && Math.abs(other[n] - caught) <= 420 && <path d={`M${X(n)} ${Y(other[n])}V${Y(v)}`} className="gap" />}
            <circle cx={X(n)} cy={Y(v)} r={6} className="dot-a" />
          </g>
        ))}
        {Array.from({ length: YEARS + 1 }, (_, n) => (
          <text key={n} x={X(n)} y={352}>
            {n ? n : "today"}
          </text>
        ))}
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        <p className="big">
          {show === "own" ? (
            c ? (
              <>
                After <i>n</i> years there are {base} {rest(c)} · 2ⁿ fish{dry > 0 && ", until the pond is empty"}.
              </>
            ) : (
              `There are ${base} fish, now and always.`
            )
          ) : c ? (
            <>
              Your list is the other one {c > 0 ? "plus" : "minus"} {Math.abs(c)} · 2ⁿ.
            </>
          ) : (
            "The two lists are the same."
          )}
        </p>
        <p>
          {show === "own"
            ? c
              ? `The list ${caught}, ${caught}, ${caught}, … stands still. Yours begins ${Math.abs(c)} ${c > 0 ? "above" : "below"} it, and this difference doubles: ${mine.slice(0, 6).map((v, n) => whole(v - other[n])).join(", ")}, … ${dry > 0 ? `After ${dry} ${dry === 1 ? "year" : "years"} the pond is empty.` : ""}`
              : "You have found the one beginning from which nothing changes."
            : c
              ? `The two lists differ by ${mine.slice(0, 6).map((v, n) => whole(v - other[n])).join(", ")}, … ${first === caught ? "The difference doubles. Now begin the other list elsewhere." : "The difference doubles again, although the other list does not stand still."}`
              : "Subtract them, and only zeros are left. That is a list which doubles, too."}
        </p>
      </div>
    </>
  );
}
