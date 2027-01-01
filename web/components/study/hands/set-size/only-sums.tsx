"use client";

import { useRef, useState } from "react";
import { Grip } from "../kit";
import { clamp } from "../numbers";
import { type H, plus, sign, value } from "./sums";
import "./size.css";

const U = 21;
const [W, H0] = [320, 182];
const X = (a: number) => W + U * a;
const Y = (b: number) => H0 - U * b;
const at = (v: number) => 320 + 29 * v;
const M = 4;

/** Two points of the plane and their sum, and below them their numbers on the line, with the same sum. */
export default function OnlySums() {
  const svg = useRef<SVGSVGElement>(null);
  const [p, setP] = useState<H>([3, 1]);
  const [q, setQ] = useState<H>([-4, 2]);
  const s = plus(p, q);
  const put = (set: (h: H) => void) => (x: number, y: number) => set([clamp(Math.round((x - W) / U), -M, M), clamp(Math.round((Y(0) - y) / U), -M, M)]);
  const nudge = ([a, b]: H, set: (h: H) => void) => (d: number, up: boolean) => set([clamp(a + (up ? 0 : d), -M, M), clamp(b + (up ? d : 0), -M, M)]);
  const all = [
    { name: "p", h: p, k: "a" },
    { name: "q", h: q, k: "b" },
    { name: "p + q", h: s, k: "s" },
  ];
  return (
    <>
      <svg ref={svg} viewBox="0 0 640 364" className="art sums" role="group" aria-label="Two movable points of the plane and their sum, and below them three numbers on the line">
        {Array.from({ length: 17 * 17 }, (_, i) => [(i % 17) - 8, Math.floor(i / 17) - 8]).map(([a, b]) => (
          <circle key={`${a},${b}`} className="sums__dot" cx={X(a)} cy={Y(b)} r={a % 2 || b % 2 ? 1.1 : 2.1} />
        ))}
        <path className="weave__grid" d={`M${X(-8)} ${Y(0)}H${X(8)}M${X(0)} ${Y(-8)}V${Y(8)}`} />
        <path className="sums__frame" d={`M${X(0)} ${Y(0)}L${X(p[0])} ${Y(p[1])}L${X(s[0])} ${Y(s[1])}L${X(q[0])} ${Y(q[1])}Z`} />
        <circle className="sums__s" cx={X(s[0])} cy={Y(s[1])} r="8" />
        <Grip svg={svg} x={X(p[0])} y={Y(p[1])} now={p[0]} min={-M} max={M} says={`${p[0] / 2}, ${p[1] / 2}`} kind="a" label="The point p" move={put(setP)} nudge={nudge(p, setP)} />
        <Grip svg={svg} x={X(q[0])} y={Y(q[1])} now={q[0]} min={-M} max={M} says={`${q[0] / 2}, ${q[1] / 2}`} kind="b" label="The point q" move={put(setQ)} nudge={nudge(q, setQ)} />
      </svg>
      <svg viewBox="0 0 640 64" className="art sums" role="img" aria-label={all.map(({ name, h }) => `${name} goes to ${sign(h)}`).join(", ")}>
        <path className="weave__mark" d="M10 26H630" />
        {Array.from({ length: 21 }, (_, i) => i - 10).map((v) => (
          <path key={v} className="weave__grid" d={`M${at(v)} ${v ? 21 : 14}V${v ? 31 : 38}`} />
        ))}
        {all.map(({ name, h, k }) => (
          <circle key={name} className={`sums__${k}`} cx={at(value(h))} cy="26" r="8" />
        ))}
        <text x={at(0)} y="58" textAnchor="middle">
          0
        </text>
      </svg>
      <dl className="sums__list" aria-live="polite">
        {all.map(({ name, h, k }) => (
          <div key={name}>
            <dt className={`sums__n-${k}`}>{name}</dt>
            <dd>
              ({sign([h[0], 0])}, {sign([h[1], 0])})
            </dd>
            <dd>
              {sign(h)} = {(Math.trunc(value(h) * 1000) / 1000).toFixed(3).replace("-", "−")}
              {h[1] ? "…" : ""}
            </dd>
          </div>
        ))}
      </dl>
    </>
  );
}
