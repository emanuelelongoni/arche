"use client";

import { useState } from "react";
import { Scrub } from "../kit";
import { Tap, count, list } from "../grp-permutations/draw";
import { upTo } from "../grp-permutations/perm";

const X = (i: number, n: number) => 200 + (i - (n - 1) / 2) * Math.min(66, 372 / n);
const START = { fibres: { m: 6, n: 4, f: [0, 0, 0, 1, 3, 3, 0] }, half: { m: 5, n: 5, f: [1, 0, 3, 3, 4, 0, 0] } };

/** A map of the reader's own: which thing goes to which place. */
export default function Fibres({ show = "fibres" }: { show?: "fibres" | "half" }) {
  const [{ m, n, f }, set] = useState(START[show]);
  const [held, hold] = useState<number | null>(2);
  const size = upTo(n).map((y) => f.slice(0, m).filter((v) => v === y).length);
  const [empty, more] = [upTo(n).filter((y) => !size[y]), upTo(n).filter((y) => size[y] > 1)];
  const put = (y: number) => {
    if (held === null) return;
    set({ m, n, f: f.map((v, i) => (i === held ? y : v)) });
    hold(null);
  };
  const resize = (a: number, b: number) => {
    hold(null);
    set({ m: a, n: b, f: f.map((v) => Math.min(v, b - 1)) });
  };
  const name = (y: number) => "pqrstuv"[y];
  return (
    <>
      <p>
        {show === "half" ? (
          <>As many elements as values: <Scrub value={m} min={1} max={7} px={26} label="How many on each side" on={(v) => resize(v, v)} /> on each side.</>
        ) : (
          <><Scrub value={m} min={1} max={7} px={26} label="How many elements" on={(v) => resize(v, n)} /> {m === 1 ? "element" : "elements"} and <Scrub value={n} min={1} max={7} px={26} label="How many values" on={(v) => resize(m, v)} /> {n === 1 ? "value" : "values"}.</>
        )}{" "}
        Press an element, and then the value that it is to have.
      </p>
      <div className="duo">
        <svg viewBox="0 0 400 230" className="art art--square rings" role="group" aria-label={`The map: ${upTo(m).map((i) => `${i + 1} to ${name(f[i])}`).join(", ")}`}>
          {upTo(m).map((i) => (
            <path key={i} className={`pway ${size[f[i]] > 1 ? "pway--other" : ""}`} d={`M${X(i, m)} 42L${X(f[i], n)} 176`} />
          ))}
          {upTo(m).map((i) => (
            <Tap key={i} x={X(i, m)} y={42} r={25} label={`Element ${i + 1}`} pressed={held === i} on={() => hold(held === i ? null : i)}>
              <circle r={19} className={`spot ${held === i ? "spot--other" : ""}`} />
              <text y={7}>{i + 1}</text>
            </Tap>
          ))}
          {upTo(n).map((y) => (
            <Tap key={y} x={X(y, n)} y={186} r={25} label={`Value ${name(y)}`} on={() => put(y)}>
              <circle r={19} className={`spot ${size[y] ? "spot--on" : "spot--stays"}`} />
              <text y={6}>{name(y)}</text>
            </Tap>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          {show === "fibres" ? (
            <>
              <p className="big">
                {size.join(" + ")} = {m}
              </p>
              <p>These are the sizes of the fibres over {list(upTo(n).map(name))}.</p>
              <p>
                {empty.length ? `Nothing goes to ${list(empty.map(name))}: not surjective.` : "No fibre is empty: surjective."}{" "}
                {more.length ? `${list(more.map(name))} ${more.length === 1 ? "is" : "are"} hit more than once: not injective.` : "No fibre has two elements: injective."}
              </p>
            </>
          ) : (
            <>
              <p className="big">{empty.length ? "Neither injective nor surjective." : "Injective and surjective."}</p>
              <p>
                {empty.length
                  ? `${count(empty.length, "value")} ${empty.length === 1 ? "is" : "are"} left out, ${list(empty.map(name))}. And ${m} elements on ${n - empty.length} ${n - empty.length === 1 ? "value" : "values"} cannot all stand alone.`
                  : "Nothing is hit twice, and nothing is left out."}
              </p>
              <p>{empty.length ? "Try to repair only one of the two halves." : "Now try to spoil only one of the two halves."}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
