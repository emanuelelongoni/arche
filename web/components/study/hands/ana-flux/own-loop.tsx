"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import "../ana-rates/rates.css";
import "./lake.css";
import { FIELDS, area, clear, pieces, turns, work, type FieldName, type P } from "./loops";

const WALKS: Record<"plain" | "hole", { name: string; p: P[] }[]> = {
  plain: [
    { name: "round the lake", p: [[-2, -1.5], [1.5, -2], [2.5, 0.5], [0, 2], [-2.5, 1]] },
    { name: "the other way", p: [[-2, -1.5], [-2.5, 1], [0, 2], [2.5, 0.5], [1.5, -2]] },
    { name: "a figure of eight", p: [[-2.5, -1.5], [2.5, 1.5], [2.5, -1.5], [-2.5, 1.5], [-3, 0]] },
  ],
  hole: [
    { name: "round the island", p: [[-2, -1.5], [1.5, -2], [2.5, 0.5], [0, 2], [-2.5, 1]] },
    { name: "past it", p: [[-2.5, 0.5], [0, 0.75], [2.5, 0.5], [2, 2], [-2, 2]] },
    { name: "twice round", p: [[2.5, 0], [-1.5, 2], [-1.5, -2], [2, 2], [-2.5, 0.5], [0.5, -2]] },
  ],
};
const SHOWN: Record<"plain" | "hole", FieldName[]> = { plain: ["hill", "even", "turning"], hole: ["hole", "turning"] };
const [CX, CY, U] = [230, 175, 62];
const X = (x: number) => CX + x * U;
const Y = (y: number) => CY - y * U;
const quarter = (v: number, far: number) => clamp(Math.round(v * 4) / 4, -far, far);
const GRID: P[] = Array.from({ length: 63 }, (_, i) => [((i % 9) - 4) * 0.78, (Math.floor(i / 9) - 3) * 0.78] as const);

/** The reader's closed walk through a field of arrows, and what the arrows do on the way: with the reader, and against. */
export default function OwnLoop({ show = "plain" }: { show?: "plain" | "hole" }) {
  const names = SHOWN[show];
  const walks = WALKS[show];
  const [{ field, p }, put] = useState<{ field: FieldName; p: P[] }>({ field: names[show === "hole" ? 0 : 1], p: walks[0].p });
  const svg = useRef<SVGSVGElement>(null);
  const pull = (i: number, x: number, y: number) => put((o) => ({ ...o, p: o.p.map((q, k) => (k === i ? ([quarter(x, 3.25), quarter(y, 2.5)] as const) : q)) }));
  const lost = field === "hole" && clear(p) < 0.06;
  const { parts, along, against } = pieces(field, p);
  const total = work(field, p);
  const f = FIELDS[field];
  const round = field === "hole" && !lost ? turns(p) : 0;
  const line = (sign: 1 | -1) =>
    parts
      .filter((q) => q.work * sign > 1e-9)
      .map((q) => `M${X(q.from[0]).toFixed(1)} ${Y(q.from[1]).toFixed(1)}L${X(q.to[0]).toFixed(1)} ${Y(q.to[1]).toFixed(1)}`)
      .join("");
  const many = Math.abs(round);
  return (
    <>
      <p>Pull the corners of the walk. It goes from corner to corner and back to the first. Green pieces have the arrows with you, the others have them against you.</p>
      <Choose names={names.map((n) => FIELDS[n].name)} at={names.indexOf(field)} on={(i) => put({ field: names[i], p })} label="A field of arrows" />
      <Choose names={walks.map((w) => w.name)} at={walks.findIndex((w) => w.p === p)} on={(i) => put({ field, p: walks[i].p })} label="A walk to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 350" className="art art--square" role="group" aria-label={`A closed walk with ${p.length} corners through a field of arrows: ${f.name}`}>
          {GRID.map((q) => {
            const [a, b] = f.at(q);
            const l = Math.hypot(a, b);
            if (!Number.isFinite(l) || l < 0.02) return null;
            const s = Math.min(l, 2) * 13;
            const [ex, ey] = [(a / l) * s, (-b / l) * s];
            const [x, y] = [X(q[0]) - ex / 2, Y(q[1]) - ey / 2];
            return <path key={q.join()} className="axis" d={`M${x.toFixed(1)} ${y.toFixed(1)}l${ex.toFixed(1)} ${ey.toFixed(1)}m${(-ex * 0.35 - ey * 0.22).toFixed(1)} ${(-ey * 0.35 + ex * 0.22).toFixed(1)}l${(ex * 0.35 + ey * 0.22).toFixed(1)} ${(ey * 0.35 - ex * 0.22).toFixed(1)}l${(-ex * 0.35 + ey * 0.22).toFixed(1)} ${(-ey * 0.35 - ex * 0.22).toFixed(1)}`} />;
          })}
          {field === "hole" && <circle cx={CX} cy={CY} r={9} className="hole" />}
          <path className="guide" d={`M${p.map(([x, y]) => `${X(x)} ${Y(y)}`).join("L")}Z`} />
          <path className="with" d={line(1)} />
          <path className="contrary" d={line(-1)} />
          {p.map(([x, y], i) => {
            const [u, v] = p[(i + 1) % p.length];
            const l = Math.hypot(u - x, v - y);
            if (l < 0.5) return null;
            const [ex, ey] = [(u - x) / l, (y - v) / l];
            const [mx, my] = [(X(x) + X(u)) / 2, (Y(y) + Y(v)) / 2];
            return <path key={i} className="goal" d={`M${(mx - 7 * ex - 6 * ey).toFixed(1)} ${(my - 7 * ey + 6 * ex).toFixed(1)}L${(mx + 5 * ex).toFixed(1)} ${(my + 5 * ey).toFixed(1)}L${(mx - 7 * ex + 6 * ey).toFixed(1)} ${(my - 7 * ey - 6 * ex).toFixed(1)}`} />;
          })}
          {p.map(([x, y], i) => (
            <Grip key={i} svg={svg} x={X(x)} y={Y(y)} now={x} min={-3.25} max={3.25} says={`${dec(x)} to the right, ${dec(y)} up`} kind="a" label={`Corner ${i + 1} of the walk`} move={(a, b) => pull(i, (a - CX) / U, (CY - b) / U)} nudge={(d, up) => pull(i, up ? x : x + d / 4, up ? y + d / 4 : y)} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {lost ? (
            <>
              <p className="big">Your walk runs over the island.</p>
              <p>There are no arrows there, so no work can be counted. Pull a corner away.</p>
            </>
          ) : (
            <>
              <p className="big">The work round the walk is {field === "hole" && round ? `${dec(total)}, that is ${many === 1 ? "" : `${many} times `}2π${round < 0 ? " with a minus sign" : ""}` : dec(total)}.</p>
              <p>
                {Math.abs(along) < 0.005 && Math.abs(against) < 0.005 ? (p.every(([x, y]) => x === p[0][0] && y === p[0][1]) ? "You stay where you are, so there is no work." : "The arrows are across all the way.") : `With you ${dec(along)}, against you ${dec(-against)}.`} {f.words}
              </p>
              <p>
                {field === "hole"
                  ? round
                    ? `The walk runs round the island ${many === 1 ? "once" : many === 2 ? "twice" : `${many} times`}, ${round > 0 ? "against the clock" : "with the clock"}. Pull it about: only this number counts.`
                    : "All in all the walk does not run round the island. The angle comes back to its beginning, and so does the work."
                  : field === "turning"
                    ? `Here the curl is 1 everywhere, and the work is the area inside, ${dec(area(p))}. A part that is run round with the clock counts negatively.`
                    : field === "hill"
                      ? "What goes up comes down, whatever the walk."
                      : "What the wind takes on one side it gives back on the other, whatever the walk."}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
