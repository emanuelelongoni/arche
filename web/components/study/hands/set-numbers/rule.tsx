"use client";

import { useRef, useState } from "react";
import { Choose, Grip, signed } from "../kit";
import { clamp } from "../numbers";
import { RULES, further, spoils, upTo, value, type Pair } from "./counting";
import "./rule.css";

const TOP = 8;
const at = (v: number) => 34 + v * 52;
const pair = ([m, n]: Pair) => `(${m}, ${n})`;

/** Two integers, each named by a pair in the grid. Does a rule for pairs give the same integer, whichever names are used? */
export default function Rule() {
  const svg = useRef<SVGSVGElement>(null);
  const [{ rule, P, Q }, set] = useState<{ rule: number; P: Pair; Q: Pair }>({ rule: 1, P: [1, 3], Q: [2, 5] });
  const out = RULES[rule].make(P, Q);
  const v = value(out);
  const bad = spoils(rule, P, Q);
  const H = at(TOP) + 34;
  const line = ([m, n]: Pair) => {
    const low = Math.min(m, n);
    const far = TOP - Math.max(m, n);
    return `M${at(m - low)} ${H - at(n - low)}L${at(m + far)} ${H - at(n + far)}`;
  };
  const grip = (which: "P" | "Q") => {
    const [m, n] = which === "P" ? P : Q;
    const put = (x: number, y: number) => set({ rule, P, Q, [which]: [clamp(Math.round(x), 0, TOP), clamp(Math.round(y), 0, TOP)] });
    return <Grip svg={svg} x={at(m)} y={H - at(n)} now={value([m, n])} says={`${pair([m, n])}, the integer ${m - n}`} kind={which === "P" ? "a" : "b"} label={which === "P" ? "The first pair" : "The second pair"} move={(x, y) => put((x - 34) / 52, (H - y - 34) / 52)} nudge={(d, up) => (up ? put(m, n + d) : put(m + d, n))} />;
  };
  return (
    <>
      <Choose names={RULES.map((r) => r.name)} at={rule} on={(i) => set({ rule: i, P, Q })} label="A rule for pairs" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${H} ${H}`} className="art art--square lattice" role="group" aria-label="The grid of all pairs, with the two chosen ones and their diagonals">
          {upTo((TOP + 1) ** 2).map((i) => (
            <circle key={i} cx={at(i % (TOP + 1))} cy={H - at(Math.floor(i / (TOP + 1)))} r={3} className="knot" />
          ))}
          <path className="class-a" d={line(P)} />
          <path className="class-b" d={line(Q)} />
          {grip("Q")}
          {grip("P")}
        </svg>
        <div className="duo__say" style={{ "--say": "17em" } as React.CSSProperties} aria-live="polite">
          <p>
            {pair(P)} names {signed(value(P))}, and {pair(Q)} names {signed(value(Q))}. The rule gives {pair(out)}, and this names
          </p>
          <p className="big">{signed(v)}.</p>
          <p>
            {bad
              ? `But ${pair(bad.other)} is the same integer as ${pair(bad.first ? P : Q)}, and with it the rule gives ${signed(bad.v)}. So this is a rule for pairs, and not for integers.`
              : rule === 2
                ? `Both integers are 0 here, so the rule does no harm. Pull one of the points off its diagonal.`
                : `Pull a point along its diagonal: the pair ${pair(out)} changes, and the integer ${signed(v)} does not.${value(P) < 0 && value(Q) < 0 && rule === 1 ? " Minus times minus, and no sign was ever mentioned." : ""}`}
          </p>
        </div>
      </div>
    </>
  );
}
