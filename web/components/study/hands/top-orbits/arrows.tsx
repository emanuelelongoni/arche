"use client";

import { useState } from "react";
import { Act, Said, round } from "../ana-shared/plot";
import { walk } from "./walk";

const N = 8;
const FIRST = [3, 0, 5, 6, 0, 4, 7, 3];
const at = (i: number) => [230 + 165 * Math.sin((2 * Math.PI * i) / N), 230 - 165 * Math.cos((2 * Math.PI * i) / N)];
const name = (i: number) => "ABCDEFGH"[i];

/** One arrow leaves each of eight points. The reader turns the arrows. */
export default function Arrows() {
  const [to, setTo] = useState(FIRST);
  const [start, setStart] = useState(1);
  const [from, setFrom] = useState<number | null>(null);
  const { tail, cycle } = walk((x) => to[x], start);
  const [t, p] = [tail.length, cycle.length];
  const missed = to.map((_, i) => i).filter((i) => !to.includes(i));
  const met = to.map((_, i) => to.filter((x) => x === i).length);
  const press = (i: number) => {
    if (from === null) return setFrom(i);
    setTo(to.map((x, k) => (k === from ? i : x)));
    setStart(from);
    setFrom(null);
  };
  return (
    <>
      <p>{from === null ? "Press a point to turn its arrow." : `Where shall the arrow of ${name(from)} go? Press a point, perhaps ${name(from)} itself.`}</p>
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="group" aria-label="Eight points, and one arrow from each">
          {to.map((j, i) => {
            const [[x, y], [u, v]] = [at(i), at(j)];
            const cls = cycle.includes(i) ? "rl-b" : tail.includes(i) ? "rl-a" : "rl-thin";
            if (i === j) {
              const [cx, cy] = [230 + (x - 230) * 1.2, 230 + (y - 230) * 1.2];
              return <circle key={i} className={cls} cx={round(cx)} cy={round(cy)} r={17} />;
            }
            const d = Math.hypot(u - x, v - y);
            const [nx, ny] = [-(v - y) / d, (u - x) / d];
            const [cx, cy] = [(x + u) / 2 + nx * 20, (y + v) / 2 + ny * 20];
            const e = Math.hypot(u - cx, v - cy);
            const [ex, ey] = [(u - cx) / e, (v - cy) / e];
            const [hx, hy] = [u - ex * 23, v - ey * 23];
            return (
              <g key={i}>
                <path className={cls} d={`M${round(x)} ${round(y)}Q${round(cx)} ${round(cy)} ${round(hx)} ${round(hy)}`} />
                <path className={cls} d={`M${round(hx - 13 * ex - 7 * ey)} ${round(hy - 13 * ey + 7 * ex)}L${round(hx)} ${round(hy)}L${round(hx - 13 * ex + 7 * ey)} ${round(hy - 13 * ey - 7 * ex)}`} />
              </g>
            );
          })}
          {to.map((_, i) => {
            const [x, y] = at(i);
            return (
              <g key={i} role="button" tabIndex={0} aria-label={`The point ${name(i)}, whose arrow goes to ${name(to[i])}`} style={{ cursor: "pointer" }} onClick={() => press(i)} onKeyDown={(e) => (e.key === "Enter" || e.key === " ") && (e.preventDefault(), press(i))}>
                <circle className="rl-paper" cx={round(x)} cy={round(y)} r={21} style={{ fill: from === i ? "var(--wash-a, #dfe8f3)" : "var(--paper, #fff)", stroke: "currentColor", strokeWidth: met[i] > 1 ? 3.5 : 1.2 }} />
                <text x={round(x)} y={round(y + 6)} textAnchor="middle">
                  {name(i)}
                </text>
              </g>
            );
          })}
        </svg>
        <Said tall="15em">
          <p className="big">
            From {name(start)}: {t === 0 ? "no tail" : `a tail of ${t}`}, a cycle of {p}.
          </p>
          <p>
            {tail.map(name).join(" ")} {t > 0 && "| "}
            {cycle.map(name).join(" ")} | {name(cycle[0])} …
          </p>
          <p>{missed.length ? `No arrow arrives at ${missed.map(name).join(", ")}. More than one arrives at each point with a thick rim.` : "Exactly one arrow arrives at every point. Now no orbit has a tail, wherever it starts."}</p>
          <p>{missed.length ? "Turn arrows until no orbit has a tail. How few arrows must you change?" : "Can you turn one arrow so that there is still no tail?"}</p>
          <p className="hands__acts">
            <Act on={() => setStart((start + 1) % N)}>Start one point farther</Act>
            <Act on={() => (setTo(FIRST), setStart(1), setFrom(null))}>Begin again</Act>
          </p>
        </Said>
      </div>
    </>
  );
}
