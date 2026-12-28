"use client";

import { useRef, useState, type CSSProperties } from "react";
import { Choose, Frac, Grip, signed } from "../kit";
import { GROUPS, distinct, rename, total, type Shares } from "./shares";
import "./loaf.css";

// Everything for x, for y, for z.
const C = [[110, 400], [450, 400], [280, 105.6]];
const spot = (s: number[], by = 12) => [0, 1].map((k) => Math.round(s.reduce((a, v, i) => a + (v / by) * C[i][k], 0) * 10) / 10);

/** The reader's own unfair answer, its images under a group of renamings, and their average. */
export default function Loaf() {
  const [s, set] = useState<Shares>([9, 1, 2]);
  const [at, group] = useState(3);
  const svg = useRef<SVGSVGElement>(null);
  const { all } = GROUPS[at];
  const sum = total(all, s);
  const by = 12 * all.length;
  const [mx, my] = spot(sum, by);
  const [x, y] = spot(s);
  const put = (p: number, q: number) => {
    const n: Shares = [p, q, 12 - p - q];
    if (Math.min(...n) >= -2) set(n);
  };
  const move = (px: number, py: number) => {
    const z = (C[0][1] - py) / (C[0][1] - C[2][1]);
    const b = (px - C[0][0] - z * (C[2][0] - C[0][0])) / (C[1][0] - C[0][0]);
    put(Math.round((1 - b - z) * 12), Math.round(b * 12));
  };
  const shares = (v: number[], d: number) => (
    <>
      (<Frac n={v[0]} d={d} />, <Frac n={v[1]} d={d} />, <Frac n={v[2]} d={d} />)
    </>
  );
  const own = distinct(all, s) === 1;
  return (
    <>
      <p>Drag the green point: this is your answer, as unfair as you like. Then choose who is renamed.</p>
      <Choose names={GROUPS.map((g) => g.name)} at={at} on={group} label="Who is renamed" />
      <div className="duo">
        <svg ref={svg} viewBox="20 0 520 460" className="art art--square" role="group" aria-label="All ways to share, your answer, its images and their average">
          <path className="loaf-field" d={`M${C.map((c) => c.join(" ")).join("L")}Z`} />
          <path className="axis" d={`M${C.map((c) => c.join(" ")).join("L")}Z`} />
          {["x gets all", "y gets all", "z gets all"].map((t, i) => (
            <text key={t} className="cap" x={C[i][0] + (i === 2 ? 88 : 0)} y={i === 2 ? 112 : 438}>
              {t}
            </text>
          ))}
          {at === 1 && <path className="goal" strokeDasharray="7 6" d="M280 2V458" />}
          {all.map((g, i) => {
            const [px, py] = spot(rename(g, s));
            return (
              <g key={i}>
                <path className="guide" d={`M${px} ${py}L${mx} ${my}`} />
                <circle cx={px} cy={py} r={7} className="found" />
              </g>
            );
          })}
          <circle cx={mx} cy={my} r={9} className="dot-b" />
          <Grip svg={svg} x={x} y={y} now={s[0]} min={-2} max={16} says={`x gets ${signed(s[0])}, y ${signed(s[1])} and z ${signed(s[2])} twelfths`} kind="a" label="Your answer" move={move} nudge={(d, up) => (up ? put(s[0] - d, s[1]) : put(s[0] - d, s[1] + d))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as CSSProperties}>
          <p>Your answer is {shares(s, 12)}.</p>
          <p className="big">The average is {shares(sum, by)}.</p>
          <p>
            {at === 0
              ? "You have asked only yourself. If nobody is renamed, every answer is symmetric, and yours stays as it is."
              : own
                ? "None of these renamings moves your answer. It was symmetric already."
                : at === 1
                  ? "The exchange leaves this point alone, but also every other point of the broken line, however far one draws it. Another answer can lead to another average."
                  : at === 2
                    ? "Three images are enough. The turns leave only the middle alone, so every answer leads there."
                    : `Your answer has ${distinct(all, s)} different images. The renamings leave only the middle alone, so every answer leads there.`}{" "}
            {Math.min(...s) < 0 && "Somebody owes bread in your answer. The average does not mind."}
          </p>
        </div>
      </div>
    </>
  );
}
