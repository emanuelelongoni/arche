"use client";

import { Press } from "../alg-shared/press";
import { Choose, kept } from "../kit";
import { HOURS, KEYS, fault, moved } from "./heaps";
import "../alg-shared/small.css";

const GIVEN = [
  { name: "same remainder by 4", heap: HOURS.map((h) => h % 4) },
  { name: "early and late", heap: HOURS.map((h) => (h < 6 ? 0 : 1)) },
  { name: "0 alone", heap: HOURS.map((h) => (h ? 1 : 0)) },
  { name: "three watches", heap: HOURS.map((h) => Math.floor(h / 4)) },
];
const own = kept({ heap: HOURS.map((h) => (h % 4) % 3) });
const [C, R] = [170, 132];
const FILL = ["var(--canopy)", "#b9671a", "#52645a", "#7a5aa0", "#2f6f8f", "#8c2f39"];
const NAME = "ABCDEF";
const at = (h: number) => [C + R * Math.sin((h * Math.PI) / 6), C - R * Math.cos((h * Math.PI) / 6)].map((v) => +v.toFixed(1));
const COUNT = ["", "One heap", "Two heaps", "Three heaps", "Four heaps", "Five heaps", "Six heaps"];

/** The reader puts the twelve hours into heaps and sees whether one can calculate with these: with the sum (`sum`), or with the later of two hours (`later`). */
export default function OwnHeaps({ show = "sum" }: { show?: "sum" | "later" }) {
  const { heap } = own.use();
  const k = show === "sum" ? 0 : 1;
  const { of } = KEYS[k];
  const bad = fault(heap, of);
  const n = new Set(heap).size;
  const both = !fault(heap, KEYS[1 - k].of);
  const mark = bad ? [bad.a, bad.b] : [];
  const out = bad ? [of(bad.a, bad.c), of(bad.b, bad.c)] : [];
  return (
    <>
      <p>{show === "sum" ? "Put the hours into heaps of your own: press an hour, and it goes to the next heap." : "Here are your heaps again, and now the key is another one: the later of two hours."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.heap.join() === heap.join())} on={(i) => own.set({ heap: GIVEN[i].heap })} label="Heaps to begin with" />
      <div className="duo duo--even">
        <svg viewBox="0 0 340 340" className="art art--square" role="group" aria-label="The twelve hours in their heaps" style={{ maxWidth: 400, margin: "0 auto" }}>
          <circle cx={C} cy={C} r={R} className="axis" />
          {HOURS.map((h) => (
            <Press key={h} x={at(h)[0]} y={at(h)[1]} label={`${h} in heap ${NAME[heap[h]]}`} on={() => own.set({ heap: moved(heap, h) })}>
              <circle r={18} fill={FILL[heap[h]]} />
              {mark.includes(h) && <circle r={23} className="goal" style={{ strokeWidth: 2.4 }} />}
              <text style={{ fill: "#fff", fontWeight: 600 }}>{h}</text>
            </Press>
          ))}
          {[...Array(n).keys()].map((i) => (
            <g key={i} transform={`translate(${C + (i - (n - 1) / 2) * 30} ${C})`}>
              <circle r={12} fill={FILL[i]} />
              <text dominantBaseline="central" style={{ fill: "#fff" }}>
                {NAME[i]}
              </text>
            </g>
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12.5em" } as React.CSSProperties}>
          {bad ? (
            <>
              <p className="big">These heaps do not calculate.</p>
              <p>
                {bad.a} and {bad.b} are both in heap {NAME[heap[bad.a]]}. {show === "sum" ? `Add ${bad.c} to each. This gives ${out[0]}, in heap ${NAME[heap[out[0]]]}, and ${out[1]}, in heap ${NAME[heap[out[1]]]}.` : `Compare each with ${bad.c}. The later one is ${out[0]}, in heap ${NAME[heap[out[0]]]}, and ${out[1]}, in heap ${NAME[heap[out[1]]]}.`}
              </p>
              <p>So nobody can say in which heap the {show === "sum" ? "sum" : "later one"} lies if only the heaps {NAME[heap[bad.a]]} and {NAME[heap[bad.c]]} are known.</p>
            </>
          ) : (
            <>
              <p className="big">{COUNT[n]}, and {n === 1 ? "it calculates" : "they calculate"}.</p>
              <p>
                {show === "sum"
                  ? n === 1
                    ? "Everything has been forgotten, and nothing can go wrong."
                    : `An hour is put with those that have the same remainder by ${n}. So all heaps are equally large, and the heap of 0 knows the others.`
                  : n === 1
                    ? "Everything has been forgotten, and nothing can go wrong."
                    : "Between two hours of one heap no hour of another heap lies. For this key nothing else is needed, and the sizes may be as you like."}
              </p>
              {n > 1 && <p>{both ? "They would also do for the other key." : `For ${KEYS[1 - k].name} they would not do.`}</p>}
            </>
          )}
        </div>
      </div>
    </>
  );
}
