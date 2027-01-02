"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp } from "../numbers";
import { Board, n1 } from "../ana-plane/parts";
import { layers, mixed, sorted, total } from "./coins";
import "./measure.css";

const GIVEN = [
  { name: "a purse", c: [2, 5, 1, 2, 2, 1, 5, 0, 2, 1] },
  { name: "0 and 4 in turn", c: [0, 4, 0, 4, 0, 4, 0, 4, 0, 4] },
  { name: "a staircase", c: [0, 0, 1, 1, 2, 2, 3, 3, 4, 4] },
  { name: "all alike", c: Array(10).fill(3) as number[] },
];
/** The reader's own function on ten pieces, first counted by values and then in layers. */
const own = kept({ c: GIVEN[0].c, t: 1 });
const TOP = 5;
const [X, Y] = [(x: number) => 24 + x * 31, (y: number) => 270 - y * 48];

/** A function with ten columns, and the same area sorted by values (`values`) or cut into layers (`layers`). */
export default function Purse({ show = "values" }: { show?: "values" | "layers" }) {
  const { c, t } = own.use();
  const box = useRef<SVGSVGElement>(null);
  const byLayer = show === "layers";
  const parts = sorted(c);
  const beds = layers(c, TOP);
  const some = parts.filter((p) => p.value > 0);
  const put = (i: number, v: number) => own.set({ c: c.map((x, j) => (j === i ? clamp(Math.round(v), 0, TOP) : x)) });
  const ends = parts.map((_, i) => parts.slice(0, i).reduce((s, p) => s + p.length, 0));
  return (
    <>
      <p>{byLayer ? "Your columns again, now cut into layers. Choose a height t: how long is the set where your function is larger than t?" : "Your own function. It stands on ten pieces of the length 1. Pull the columns up and down."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.c.join() === c.join())} on={(i) => own.set({ c: GIVEN[i].c })} label="A function to begin with" />
      <Board w={700} h={300} box={box} label={`The ten columns ${c.join(", ")}, and beside them the same area ${byLayer ? "in layers" : "sorted"}`} over={c.map((v, i) => <Grip key={i} svg={box} x={X(i) + 15.5} y={Y(v)} now={v} min={0} max={TOP} kind="a" label={`Column ${i + 1}`} move={(_, y) => put(i, (270 - y) / 48)} nudge={(d) => put(i, v + d)} />)}>
        {c.map((v, i) => (byLayer ? Array.from({ length: v }, (_, k) => <rect key={`${i} ${k}`} x={X(i)} y={Y(k + 1)} width={31} height={48} className={`msr-coin${k === t ? " msr-coin--on" : ""}`} />) : <rect key={i} x={X(i)} y={Y(v)} width={31} height={48 * v} className="msr-coin" />))}
        {byLayer
          ? beds.map((l, k) => <rect key={k} x={X(0) + 345} y={Y(k + 1)} width={31 * l} height={l ? 48 : 0} className={`msr-coin${k === t ? " msr-coin--on" : ""}`} />)
          : parts.map((p, i) => (
              <g key={p.value}>
                <rect x={X(ends[i]) + 345} y={Y(p.value)} width={31 * p.length} height={48 * p.value} className="msr-coin" />
                <text x={n1(X(ends[i] + p.length / 2) + 345)} y={290}>
                  {p.length}
                </text>
              </g>
            ))}
        <path className="pl-axes" d="M14 270H344M359 270H689" />
      </Board>
      <div className="duo__say" aria-live="polite" style={{ "--say": byLayer ? "10em" : "8.5em" } as React.CSSProperties}>
        {byLayer ? (
          <>
            <p>
              For <i>t</i> from <Scrub value={t} min={0} max={TOP - 1} px={24} label="The layer" on={(v) => own.set({ t: v })} /> to {t + 1}, without the end, the layer is {beds[t]} long.
            </p>
            <p className="big">
              {beds.join(" + ")} = {total(c)}.
            </p>
            <p>{total(c) === 0 ? "There is nothing to cut." : "Pushed together, each layer lies on a longer one or on one of the same length. So the picture on the right is your function with its values in falling order. The integral does not notice the difference."}</p>
          </>
        ) : (
          <>
            <p>
              From left to right: {c.join(" + ")} = {total(c)}.
            </p>
            <p className="big">{some.length ? `Sorted: ${some.map((p) => `${p.value} · ${p.length}`).join(" + ")} = ${total(c)}.` : "Sorted: 0 · 10 = 0."}</p>
            <p>
              {parts.length === 1 ? "One value only, so there is nothing to sort." : "Sorting asks only how long the set is on which a value occurs, and not where it lies."}{" "}
              {parts.length > 1 && (
                <button type="button" className="drill__link" onClick={() => own.set({ c: mixed(c) })}>
                  Mix the columns
                </button>
              )}
            </p>
          </>
        )}
      </div>
    </>
  );
}
