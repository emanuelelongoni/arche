"use client";

import { useRef, useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { Board, n1 } from "../ana-plane/parts";
import { num } from "../ana-plane/two";
import { GROWING, under } from "./coins";
import "./measure.css";

const TOPS = [1.25, 1.25, 6];

/** The step of the proof in which a factor c is given away: where has the function number n grown over cs? */
export default function GiveIn() {
  const [{ g, n, c }, set] = useState({ g: 0, n: 4, c: 1 });
  const box = useRef<SVGSVGElement>(null);
  const f = GROWING[g];
  const from = Math.min(1, f.since(n, c));
  const unit = 240 / TOPS[g];
  const [X, Y] = [(x: number) => n1(30 + x * 400), (y: number) => n1(270 - Math.min(y, TOPS[g] * 1.3) * unit)]; // What is higher than the picture leaves it at the top.
    const places = [...Array.from({ length: 201 }, (_, i) => Math.max(i / 200, 0.0002)), f.corner?.(n) ?? 1].sort((x, y) => x - y);
  const curve = (h: (x: number) => number) => `M${places.map((x) => `${(30 + x * 400).toFixed(2)} ${Y(h(x))}`).join("L")}`;
  const steps = (k: number) => `M${f.simple.map(({ to, value }, i) => `${X(i ? f.simple[i - 1].to : 0)} ${Y(k * value)}H${X(to)}`).join("L")}`;
  const got = under(f, c, from);
  const [whole, none] = [from === 0, from === 1];
  return (
    <>
      <p>The grey line is the limit f. The brown steps are cs, with the factor c that you give away. The strong line at the bottom is the set where the function number n has grown over cs.</p>
      <Choose names={GROWING.map((o) => o.name)} at={g} on={(i) => set((s) => ({ ...s, g: i }))} label="The growing functions" />
      <div className="duo">
        <Board h={300} box={box} label={`The function number ${n} and the steps of cs`}>
          <path className="pl-line" d={curve(f.limit)} />
          {c < 1 && <path className="pl-line pl-line--b pl-line--dash" d={steps(1)} opacity={0.5} />}
          <path className="pl-line pl-line--b" d={steps(c)} />
          <path className="pl-line pl-line--a" d={curve((x) => f.of(n, x))} />
          <path className="pl-axes" d="M20 270H440" />
                    {!none && <path className="msr-set" d={`M${X(from)} 270H${X(1)}`} />}
          {none && g === 1 && <circle className="msr-dot" cx={X(1)} cy={270} r={6} />}
          <text x={X(0)} y={292}>0</text>
          <text x={X(1)} y={292}>1</text>
        </Board>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p>
            <i>n</i> = <Scrub value={n} min={1} max={60} px={8} label="The number n" on={(v) => set((s) => ({ ...s, n: v }))} />, <i>c</i> = <Scrub value={c} min={0.5} max={1} step={0.05} label="The factor c" show={(v) => num(v)} on={(v) => set((s) => ({ ...s, c: Math.round(v * 20) / 20 }))} />
          </p>
          <p className="big">{whole ? "Grown over everywhere." : none ? (g === 1 ? "Grown over only at 1." : "Grown over nowhere.") : g === 1 ? `Grown over where x ≥ ${n === 1 ? num(c) : `${num(c)}/${n}, about ${num(from, 3)}`}.` : `Grown over where x > ${num(from, 4)}.`}</p>
          <p>
            So the area of f<sub>n</sub>, which is {dec(f.area(n), 3)}, is at least {dec(got, 3)}, both rounded.{" "}
            {g === 0
              ? c === 1
                ? "With c = 1 nothing is ever gained, however large n is. Give in a little: make c smaller."
                : whole
                  ? "A little was given away, and from now on it holds at all points."
                  : "Not yet. Let n grow."
              : g === 1
                ? "Near 0 some points always come later. But the set grows, and its length tends to 1. That is all the proof needs."
                : whole
                  ? c === 1
                    ? "Here some function has grown over s itself, and nothing had to be given away. But one cannot count on that."
                    : "From now on it holds at all points."
                  : "Where s is high the function comes last. Let n grow."}
          </p>
        </div>
      </div>
    </>
  );
}
