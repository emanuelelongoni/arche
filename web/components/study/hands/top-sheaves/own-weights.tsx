"use client";

import { useRef, useState } from "react";
import { Grip, Scrub, signed } from "../kit";
import { clamp } from "../numbers";
import { average, depth, turns, weights, type Ends } from "./weights";
import "./sheaves.css";

const W = 640;
const X = (t: number) => (t / 360) * W;
const Y = (v: number) => 74 - v * 30;
const ROW = [318, 350, 382];
const PLACES = Array.from({ length: 361 }, (_, i) => i);
const ARC = [1, 0, 2, 1, 0, 2];
const NAMES = ["The beginning of arc 1", "The end of arc 0", "The beginning of arc 2", "The end of arc 1", "The beginning of arc 0", "The end of arc 2"];
const often = (n: number) => (n === 1 ? "once" : n === 2 ? "twice" : `${n} times`);

/** A table of whole numbers on a ring and three arcs of the reader's: averages, and the direction that they have in common. */
export default function OwnWeights() {
  const svg = useRef<SVGSVGElement>(null);
  const [c, put] = useState([0, 0, 1]);
  const [ends, move] = useState<Ends>([20, 100, 140, 220, 260, 340]);
  const inside = PLACES.map((x) => depth(ends, x));
  const share = PLACES.map((x) => weights(ends, x));
  const n = turns(c);
  /** The pieces of a curve over arc i. Arc 0 has two, since the ring is cut open inside it. */
  const curve = (i: number, y: (x: number) => number) => {
    let d = "";
    PLACES.forEach((x) => {
      if (inside[x][i] > 0) d += `${x && inside[x - 1][i] > 0 ? "L" : "M"}${X(x).toFixed(1)} ${y(x).toFixed(1)}`;
    });
    return d;
  };
  const to = (e: number, v: number) => move(ends.map((w, i) => (i === e ? clamp(Math.round(v), (i ? ends[i - 1] : 0) + 12, (i < 5 ? ends[i + 1] : 360) - 12) : w)) as Ends);
  const set = (k: number) => (v: number) => put(c.map((w, i) => (i === k ? v : w)));
  return (
    <>
      <p>
        A ring, covered by three arcs, and a table of whole numbers: f<sub>01</sub> = <Scrub value={c[0]} min={-2} max={2} px={24} label="The number f 0 1" on={set(0)} />, f<sub>12</sub> = <Scrub value={c[1]} min={-2} max={2} px={24} label="The number f 1 2" on={set(1)} />, f<sub>02</sub> ={" "}
        <Scrub value={c[2]} min={-2} max={2} px={24} label="The number f 0 2" on={set(2)} />. Pull the ends of the arcs too.
      </p>
      <svg ref={svg} viewBox={`0 0 ${W} 410`} className="art art--square" role="group" aria-label="The ring laid out flat: the three averages, their common direction, the weights and the arcs">
        {[-2, -1, 0, 1, 2].map((v) => (
          <path key={v} className="turn-line" d={`M0 ${Y(v)}H${W}`} />
        ))}
        {[0, 1, 2].map((i) => (
          <path key={i} className={`hand hand--${i}`} d={curve(i, (x) => Y(average(ends, c, i, x)))} />
        ))}
        {Array.from({ length: 40 }, (_, j) => 5 + 9 * j).map((x) => {
          const i = inside[x].findIndex((v) => v > 0);
          return <path key={x} className="pointer" d="M-6 0H6M2 -3.5L6 0L2 3.5" transform={`translate(${X(x)} 172) rotate(${(-360 * average(ends, c, i, x)).toFixed(1)})`} />;
        })}
        <path className="axis" d={`M0 284H${W}`} />
        {[0, 1, 2].map((i) => (
          <path key={i} className={`hand hand--${i}`} d={curve(i, (x) => 284 - 64 * share[x][i])} />
        ))}
        {[0, 1, 2].map((i) => (
          <path key={i} className={`hand hand--${i}`} d={curve(i, () => ROW[i])} />
        ))}
        {ends.map((e, j) => (
          <Grip key={j} svg={svg} x={X(e)} y={ROW[ARC[j]]} now={e} min={(j ? ends[j - 1] : 0) + 12} max={(j < 5 ? ends[j + 1] : 360) - 12} says={`${e} degrees`} kind={j % 2 ? "a" : "b"} label={NAMES[j]} move={(x) => to(j, (x / W) * 360)} nudge={(d) => to(j, e + 2 * d)} />
        ))}
      </svg>
      <p>From above: the three averages g, their common direction, the weights, and the arcs. The ends of the picture are the same place.</p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7.5em" } as React.CSSProperties}>
        <p className="big">{n ? `This direction turns ${often(Math.abs(n))} on the way around.` : "This direction does not turn around on the way."}</p>
        <p>
          Where two arcs meet, the averages differ by your whole number, so there they show the same direction.{" "}
          {n
            ? "No continuous angle on the whole ring belongs to it. So no whole numbers can correct your table away."
            : "So a continuous angle on the whole ring belongs to it, and whole numbers are enough to correct your table away."}
        </p>
        <p>The ends of the arcs change the direction at each place, but not how often it turns.</p>
      </div>
    </>
  );
}
