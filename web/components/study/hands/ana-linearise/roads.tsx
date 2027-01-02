"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Axes, Board, plane } from "../ana-plane/parts";
import { num, type Pair } from "../ana-plane/two";
import { HOLE, RULES, road } from "./sums";

/** A road with one corner, and what a prescribed rule of slopes gains on it: from (0, 0) to (1, 1), or from one side of a hole to the other. */
export default function Roads({ show = "plane" }: { show?: "plane" | "hole" }) {
  const hole = show === "hole";
  const [{ r, m }, set] = useState({ r: 0, m: (hole ? [0.5, 1] : [1, 0]) as Pair });
  const box = useRef<SVGSVGElement>(null);
  const p = hole ? plane(230, 200, 130) : plane(150, 250, 130);
  const [from, to]: Pair[] = hole ? [[1, 0], [-1, 0]] : [[0, 0], [1, 1]];
  const [lo, hi]: Pair[] = hole ? [[-1.5, -1.25], [1.5, 1.25]] : [[-1, -1], [2, 1.75]];
  const rule = hole ? HOLE : RULES[r];
  const g = road(rule, [from, m, to]);
  const go = (x: number, y: number) => set((s) => ({ ...s, m: [clamp(Math.round(x * 4) / 4, lo[0], hi[0]), clamp(Math.round(y * 4) / 4, lo[1], hi[1])] }));
  const [mx, my] = p.at(m);
  const [first, second] = g.pieces;
  return (
    <>
      <p>
        {hole ? "A road from (1, 0) to (−1, 0). Pull its corner round the hole." : "A road from (0, 0) to (1, 1). Pull its corner, and see what the rule makes you climb."}
      </p>
      {!hole && <Choose names={RULES.map((x) => x.name)} at={r} on={(i) => set((s) => ({ ...s, r: i }))} label="The rule" />}
      <div className="duo">
        <Board box={box} label="A road with one corner" over={<Grip svg={box} x={mx} y={my} now={m[0]} min={lo[0]} max={hi[0]} says={`(${dec(m[0])}, ${dec(m[1])})`} kind="b" label="The corner of the road" move={(x, y) => go(...p.back(x, y))} nudge={(d, up) => (up ? go(m[0], m[1] + d / 4) : go(m[0] + d / 4, m[1]))} />}>
          <Axes p={p} />
          {!hole && <path className="pl-line pl-line--dash" d={p.path([from, to])} />}
          <path className="pl-line pl-line--a" d={p.path([from, m, to])} />
          {[from, to].map((q, i) => (
            <circle key={i} cx={p.at(q)[0]} cy={p.at(q)[1]} r={6} className="dot-a" />
          ))}
          {hole && <circle cx={230} cy={200} r={8} className="hole" />}
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {g.all === null ? (
            <>
              <p className="big">Your road leads through the hole.</p>
              <p>There the rule says nothing. Pull the corner up or down.</p>
            </>
          ) : (
            <>
              <p className="big">On this road you climb {num(g.all)}.</p>
              <p>
                On the first piece it is {num(first!)}, on the second {num(second!)}.
              </p>
              <p>
                {hole
                  ? `Wherever the corner is ${m[1] > 0 ? "above" : "below"} the axis, it is ${m[1] > 0 ? "π" : "−π"}, about ${dec(g.all)}. On the other side it is ${m[1] > 0 ? "−π" : "π"}. So the two sides differ by 2π, however close to the hole you go.`
                  : r === 1
                    ? "Every road gives 1. This rule is the derivative of xy, and every road measures the same difference."
                    : g.all === 0
                      ? "On the straight way it is 0 too. Now move the corner off this line."
                      : "On the straight way it is 0. A function has only one difference between two points, so none has this rule as its derivative. " + (g.all === 3 ? "You have found the road that climbs 3." : "Can you find a road that climbs 3?")}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
