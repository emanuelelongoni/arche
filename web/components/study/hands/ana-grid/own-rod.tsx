"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { clamp, dec } from "../numbers";
import { after, begin, PIECES, STARTS, type Way } from "./heat";
import { Size } from "./size";

const WAYS: { name: string; way: Way }[] = [
  { name: "Old neighbours", way: "old" },
  { name: "New neighbours", way: "new" },
  { name: "Half and half", way: "half" },
];
const LONG = [0.25, 0.5, 0.6, 1, 2, 5, 10, 25];
const [ZERO, UNIT] = [220, 185];
const X = (j: number) => 20 + (j * 520) / PIECES;
const Y = (v: number) => Math.round((ZERO - clamp(v, -3, 3) * UNIT) * 10) / 10;
const line = (v: number[]) => `M${v.map((y, j) => `${X(j)} ${Y(y)}`).join("L")}`;
const Heat = ({ v }: { v: number }) => (v < 0 ? <>−<Size v={-v} /></> : <Size v={v} />);

/** The reader's own rod: the start, the number s, the steps, and with `show=new` also whose temperature counts. */
export default function OwnRod({ show = "old" }: { show?: "old" | "new" }) {
  const more = show === "new";
  const [start, setStart] = useState(more ? 1 : 0);
  const [way, setWay] = useState<Way>(more ? "new" : "old");
  const [plain, setPlain] = useState(0.5);
  const [long, setLong] = useState(4);
  const [n, setN] = useState(more ? 1 : 20);
  const s = more ? LONG[long] : plain;
  const first = begin(start);
  const v = after(way, first, s, n);
  const [low, high] = [Math.min(...v), Math.max(...v)];
  const absurd = low < -1e-9 || high > 1 + 1e-9;
  const own = 1 - 2 * s;
  return (
    <>
      {more && (
        <div>
          <Choose names={WAYS.map((w) => w.name)} at={WAYS.findIndex((w) => w.way === way)} on={(i) => setWay(WAYS[i].way)} label="Whose temperature counts" />
        </div>
      )}
      <div>
        <Choose names={STARTS.map((x) => x.name)} at={start} on={setStart} label="The rod at the start" />
      </div>
      <p>
        Take <i>s</i> = {more ? <Scrub value={long} min={0} max={LONG.length - 1} px={22} show={(i) => LONG[i]} label="The number s" on={setLong} /> : <Scrub value={plain} min={0} max={1} step={0.05} px={12} show={(x) => dec(x)} label="The number s" on={(x) => setPlain(Math.round(x * 100) / 100)} />} and make <Scrub value={n} min={0} max={60} px={7} label="Number of steps" on={setN} /> {n === 1 ? "step" : "steps"}.
      </p>
      <div className="duo">
        <svg viewBox="0 0 560 300" className="art" role="img" aria-label="The temperatures on the rod, at the start and now">
          <defs>
            <clipPath id={`own-rod-${show}`}>
              <rect x={0} y={0} width={560} height={300} />
            </clipPath>
          </defs>
          <path className="axis" d={`M10 ${ZERO}H550`} />
          <path className="goal" d={line(first)} style={{ opacity: 0.4 }} />
          <g clipPath={`url(#own-rod-${show})`}>
            <path className="hop hop-b" d={line(v)} style={{ strokeWidth: 2.4 }} />
            {v.map((y, j) => (
              <circle key={j} cx={X(j)} cy={Y(y)} r={4.5} style={{ fill: "var(--other)" }} />
            ))}
          </g>
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{n === 0 ? "The start." : s === 0 ? "Nothing is exchanged." : absurd ? (high > 9 ? "Nonsense." : low < -1e-9 ? "Colder than anything was before." : "Hotter than anything was before.") : "No place is hotter or colder than all were before."}</p>
          <p>
            The hottest place has now <Heat v={high} />, and the coldest one <Heat v={low} />. At the start all values were between 0 and 1.
          </p>
          <p>
            {way === "old"
              ? (own === 0 ? "In each step a place takes the mean of its two neighbours." : `In each step a place counts its own temperature with the weight ${dec(own)}. ${own < 0 ? "It gives away more than it has." : "The rest comes from its neighbours."}`)
              : way === "new"
                ? "Each step solves 19 equations at once. The hottest place can only have been hotter before, whatever s is."
                : absurd
                  ? "The half with the old neighbours gave away too much, and the half with the new ones did not make up for it."
                  : own + s < 0
                    ? "The half with the old neighbours gives away too much here. This time it cannot be seen."
                    : "The half with the old neighbours is an average here."}
          </p>
        </div>
      </div>
    </>
  );
}
