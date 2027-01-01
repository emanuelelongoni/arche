"use client";

import { useRef } from "react";
import { Choose, Grip, kept, signed } from "../kit";
import { clamp } from "../numbers";
import { count } from "../nt-division/parts";
import { upTo } from "../nt-division/whole";
import { Axes, plus, to } from "./parts";
import "./whole.css";

/** Fields with the second member ω of an integral basis, its two images, and the discriminant. */
const FIELDS = [
  { name: "√2", w: "√2", u: Math.SQRT2, v: -Math.SQRT2, disc: 8 },
  { name: "√5", w: "φ", u: (1 + Math.sqrt(5)) / 2, v: (1 - Math.sqrt(5)) / 2, disc: 5 },
  { name: "√3", w: "√3", u: Math.sqrt(3), v: -Math.sqrt(3), disc: 12 },
];
const own = kept({ f: 0, one: [2, 1], two: [-1, 1] });
const [U, M] = [36, 6];

/** Two whole numbers of a field, drawn by their two images: the cell they span, its discriminant, and how much they miss. */
export default function TwoNumbers() {
  const { f, one, two } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const F = FIELDS[f];
  const at = (a: number, b: number) => [to(230 + (a + b * F.u) * U), to(230 - (a + b * F.v) * U)];
  const inside = (a: number, b: number) => [a + b * F.u, a + b * F.v].every((t) => Math.abs(t) <= M);
  const all = upTo(29).flatMap((i) => upTo(29).map((j) => [i - 14, j - 14])).filter(([a, b]) => inside(a, b));
  const index = Math.abs(one[0] * two[1] - one[1] * two[0]);
  const set = (k: "one" | "two", a: number, b: number) => inside(a, b) && own.set({ [k]: [a, b] });
  const grip = (k: "one" | "two", kind: "a" | "b", [a, b]: number[]) => {
    const [x, y] = at(a, b);
    return (
      <Grip
        svg={svg}
        x={x}
        y={y}
        now={a}
        min={Math.min(...all.map((c) => c[0]))}
        max={Math.max(...all.map((c) => c[0]))}
        says={plus(a, b, F.w)}
        kind={kind}
        label={k === "one" ? "The first number" : "The second number"}
        move={(x, y) => {
          const [p, q] = [clamp((x - 230) / U, -M, M), clamp((230 - y) / U, -M, M)];
          const n = all.reduce((best, c) => (Math.hypot(c[0] + c[1] * F.u - p, c[0] + c[1] * F.v - q) < Math.hypot(best[0] + best[1] * F.u - p, best[0] + best[1] * F.v - q) ? c : best));
          own.set({ [k]: n });
        }}
        nudge={(d, upright) => (upright ? set(k, a, b + d) : set(k, a + d, b))}
      />
    );
  };
  const [p, q, r] = [at(one[0], one[1]), at(one[0] + two[0], one[1] + two[1]), at(two[0], two[1])];
  const reached = ([a, b]: number[]) => (index ? (a * two[1] - b * two[0]) % index === 0 && (b * one[0] - a * one[1]) % index === 0 : false);
  return (
    <>
      <p>
        All whole numbers of the field, each at the place of its two images. Pull two of them.
      </p>
      <Choose names={FIELDS.map((f) => `the field of ${f.name}`)} at={f} on={(i) => own.set({ f: i, one: FIELDS[i].disc === 5 ? [1, 1] : [2, 1], two: [-1, 1] })} label="The field" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 460 460" className="art art--square" role="group" aria-label={`The cell of ${plus(one[0], one[1], F.w)} and ${plus(two[0], two[1], F.w)}`}>
          <defs>
            <clipPath id="nt-two">
              <rect x="4" y="4" width="452" height="452" />
            </clipPath>
          </defs>
          <Axes />
          <path clipPath="url(#nt-two)" className="nt-cell" d={`M230 230L${p.join(" ")}L${q.join(" ")}L${r.join(" ")}Z`} />
          {all.map(([a, b]) => {
            const [x, y] = at(a, b);
            const on = reached([a, b]);
            return <circle key={`${a} ${b}`} cx={x} cy={y} r={on ? 5.6 : 3.4} className="nt-dot" data-on={on || undefined} />;
          })}
          {grip("two", "b", two)}
          {grip("one", "a", one)}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">The discriminant is {index * index * F.disc}.</p>
          <p>
            Your numbers are {plus(one[0], one[1], F.w)} and {plus(two[0], two[1], F.w)}
            {F.w === "φ" ? ", with φ = (1 + √5)/2" : ""}.
          </p>
          <p>
            {!index
              ? one.concat(two).every((v) => !v)
                ? "Both are 0, and there is no cell."
                : "They lie on one line through 0. There is no cell, and they are no basis of the field."
              : index === 1
                ? `No whole number is missing. The cell is as small as it can be, and ${F.disc} is the discriminant of the field.`
                : `It is ${index}² · ${F.disc}. Your cell is ${index} times as large as the smallest, so ${count(index, "shifted copy", "shifted copies")} of your grid are needed for all whole numbers.`}
          </p>
          {index > 1 && F.disc !== 5 && <p>For {F.disc} alone the test would be silent: a square divides it, and still nothing is missing.</p>}
        </div>
      </div>
    </>
  );
}
