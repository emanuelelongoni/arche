"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Axes, Board, plane } from "../ana-plane/parts";
import { LARGEST, STRAIGHT, SUM, nearest, num, type Pair } from "../ana-plane/two";

const LENGTHS = [STRAIGHT, SUM, LARGEST];
const WALKS = ["straight across", "along the grid", "both ways at once"];
const LINES: Pair[] = [[2, 1], [1, 1], [2, 0]];
const p = plane(110, 310, 62);

/** The free tram through (0, 0), a house, and the place where one gets off. */
export default function Tram() {
  const [{ l, u, house, off }, set] = useState({ l: 0, u: 0, house: [1, 3] as Pair, off: 0.25 });
  const box = useRef<SVGSVGElement>(null);
  const [how, line] = [LENGTHS[l], LINES[u]];
  const stop: Pair = [off * line[0], off * line[1]];
  const walk: Pair = [house[0] - stop[0], house[1] - stop[1]];
  const cost = how.of(walk);
  const least = nearest(house, line, how);
  const good = cost < least.length + 0.005;
  const several = least.to - least.from > 1e-9;
  const go = (x: number, y: number) => set((s) => ({ ...s, house: [clamp(Math.round(x * 2) / 2, -1.5, 5), clamp(Math.round(y * 2) / 2, -1.5, 4)] }));
  /** Eighths of the way, and the exact place where a best stop is near. */
  const ride = (t: number) => {
    const b = [least.from, least.to].find((v) => Math.abs(v - t) < 0.05);
    set((s) => ({ ...s, off: clamp(b ?? Math.round(t * 8) / 8, -0.9, 5) }));
  };
  const along = (x: number, y: number) => (x * line[0] + y * line[1]) / (line[0] ** 2 + line[1] ** 2);
  const [[hx, hy], [sx, sy]] = [p.at(house), p.at(stop)];
  const at = (t: number) => `(${num(t * line[0])},\u00a0${num(t * line[1])})`;
  return (
    <>
      <p>Pull the ring along the tram, to where you want to get off. You may pull the house too.</p>
      <Choose names={WALKS} at={l} on={(i) => set((s) => ({ ...s, l: i }))} label="How one walks" />
      <Choose names={LINES.map((v) => `tram along (${v[0] / (v[1] || 2)}, ${v[1] && 1})`)} at={u} on={(i) => set((s) => ({ ...s, u: i, off: 0.25 }))} label="The tram" />
      <div className="duo">
        <Board
          box={box}
          label={`A tram line, a house, and a walk of the length ${dec(cost)}`}
          over={
            <>
              <Grip svg={box} x={sx} y={sy} now={Math.round(off * 100) / 100} min={-0.9} max={5} says={at(off)} kind="b" label="Where you get off" move={(x, y) => ride(along(...p.back(x, y)))} nudge={(d) => ride(off + d / 8)} />
              <Grip svg={box} x={hx} y={hy} now={house[0]} min={-1.5} max={5} says={`(${dec(house[0], 1)}, ${dec(house[1], 1)})`} kind="a" label="The house" move={(x, y) => go(...p.back(x, y))} nudge={(d, up) => (up ? go(house[0], house[1] + d / 2) : go(house[0] + d / 2, house[1]))} />
            </>
          }
        >
          <Axes p={p} />
          {[-3, -2, -1, 1, 2, 3, 4].map((k) => (
            <path key={k} className="pl-axes" d={p.path([-4, 6].map((t): Pair => [t * line[0], t * line[1] + k]))} />
          ))}
          <path className="pl-line" strokeWidth={3} d={p.path([-4, 6].map((t): Pair => [t * line[0], t * line[1]]))} />
          <path className="pl-fill" d={p.ball(how, house, cost)} />
          <path className="pl-line pl-line--b" d={p.path([stop, ...(l === 1 ? [[stop[0], house[1]] as Pair] : []), house])} />
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as React.CSSProperties}>
          <p className="big">
            You get off at {at(off)}, and you walk {num(cost)}.
          </p>
          <p>
            {least.length < 1e-9
              ? good
                ? "The house stands on the line. It counts as zero."
                : "The house stands on the line. You need not walk at all."
              : !good
                ? "It can be done with less. The green ball reaches over the line. Pull until it only touches it."
                : several
                  ? `Less is not possible. But this is not the only good stop: from ${at(least.from)} to ${at(least.to)} all are as good.`
                  : "Less is not possible: the ball only touches the line. This is the length of the class of your house."}
          </p>
          <p>{good && least.length > 1e-9 && `Now move the house by (${line[0] / (line[1] || 2)},\u00a0${line[1] && 1}), along the tram. The shortest walk keeps its length.`}</p>
        </div>
      </div>
    </>
  );
}
