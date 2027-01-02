"use client";

import { useRef, useState } from "react";
import { Choose, Grip, Scrub, signed } from "../kit";
import { clamp, dec } from "../numbers";
import { sum } from "../fld-shared/four";
import { partner, type Friend } from "./friend-numbers";
import "../fld-shared/tables.css";

const GIVEN: { name: string; f: Friend }[] = [
  { name: "y² + y + 1 = 0", f: { b: 1, c: 1 } },
  { name: "y² − 4y + 5 = 0", f: { b: -4, c: 5 } },
  { name: "y² + 3y + 1 = 0", f: { b: 3, c: 1 } },
  { name: "y² = 0", f: { b: 0, c: 0 } },
];
const [S, C] = [44, 170];
const near = (v: number) => (Number.isInteger(v) ? signed(v) : dec(v));
const two = (p: number, q: number, x: string) => {
  const [a, b] = [near(p), near(Math.abs(q))];
  if (Number(q.toFixed(2)) === 0) return a;
  const t = `${b === "1" ? "" : b}${x}`;
  return a === "0" || a === "0.00" ? `${q < 0 ? "−" : ""}${t}` : `${a} ${q < 0 ? "−" : "+"} ${t}`;
};

function Plane({ letter, dots, children, label, svg }: { letter: string; dots: { x: number; y: number; kind: "a" | "b" }[]; children?: React.ReactNode; label: string; svg?: React.RefObject<SVGSVGElement | null> }) {
  return (
    <svg ref={svg} viewBox={`0 0 ${2 * C} ${2 * C}`} className="art art--square" role={children ? "group" : "img"} aria-label={label}>
      <path className="axis" d={`M8 ${C}H${2 * C - 8}M${C} 8V${2 * C - 8}`} />
      <text x={C + S} y={C + 26}>
        1
      </text>
      <text x={C - 20} y={C - S + 6}>
        {letter}
      </text>
      <path className="axis" d={`M${C + S} ${C - 5}v10M${C - 5} ${C - S}h10`} />
      {dots.map(({ x, y, kind }) => (
        <circle key={kind} cx={(C + clamp(x, -4.2, 4.2) * S).toFixed(1)} cy={(C - clamp(y, -4.2, 4.2) * S).toFixed(1)} r={9} className={`dot-${kind}`} />
      ))}
      {children}
    </svg>
  );
}

/** Two people build the complex numbers. The reader says what the friend agreed on, and pulls a number of their own. */
export default function FriendsNumbers() {
  const [f, put] = useState<Friend>(GIVEN[0].f);
  const [[p, q], move] = useState([1, 2]);
  const svg = useRef<SVGSVGElement>(null);
  const x = partner(f);
  const to = (u: number, v: number) => move([clamp(Math.round(u), -3, 3), clamp(Math.round(v), -3, 3)]);
  const send = (s: 1 | -1) => ({ x: p + s * q * x!.p, y: s * q * x!.q });
  const [plus, minus] = x ? [send(1), send(-1)] : [];
  const disc = f.b * f.b - 4 * f.c;
  return (
    <>
      <p>
        Your friend agrees on{" "}
        <span className="four">
          <span>
            y² {f.b < 0 ? "−" : "+"} <Scrub value={f.b} min={-5} max={5} label="Coefficient of y" show={(v) => Math.abs(v)} on={(b) => put({ ...f, b })} />y
          </span>
          <span>
            {" "}
            {f.c < 0 ? "−" : "+"} <Scrub value={f.c} min={-5} max={9} label="Constant coefficient" show={(v) => Math.abs(v)} on={(c) => put({ ...f, c })} /> = 0
          </span>
        </span>
        . Pull the number on the left, and see where it can go.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.f.b === f.b && g.f.c === f.c)} on={(i) => put(GIVEN[i].f)} label="An agreement to begin with" />
      <div className="duo duo--even">
        <Plane letter="x" dots={[]} svg={svg} label={`Your numbers, and in them ${two(p, q, "x")}`}>
          <Grip svg={svg} x={C + p * S} y={C - q * S} now={p} min={-3} max={3} says={two(p, q, "x")} kind="a" label="Your number" move={(a, b) => to((a - C) / S, (C - b) / S)} nudge={(d, upright) => (upright ? to(p, q + d) : to(p + d, q))} />
        </Plane>
        <Plane letter="y" dots={x ? [{ ...minus!, kind: "b" }, { ...plus!, kind: "a" }] : []} label={x ? `Your friend's numbers, with the two images ${two(plus!.x, plus!.y, "y")} and ${two(minus!.x, minus!.y, "y")}` : "Your friend's numbers. Your number has no image."} />
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        {x ? (
          <>
            <p className="big">{q ? `Two places for ${two(p, q, "x")}.` : `${near(p)} is a real number, and it stays.`}</p>
            <p>
              Your <i>x</i> can go to <span className="keep">{two(x.p, x.q, "y")}</span> or to <span className="keep">{two(-x.p, -x.q, "y")}</span>, for these two have the square −1, and no others.{" "}
              {q ? (
                <>
                  So your number goes to <span className="keep">{two(plus!.x, plus!.y, "y")}</span> or to <span className="keep">{two(minus!.x, minus!.y, "y")}</span>.
                </>
              ) : (
                "Both ways of matching agree on the real numbers."
              )}{" "}
              Nothing in the calculation prefers one of them.
            </p>
          </>
        ) : (
          <>
            <p className="big">There is no place for your x.</p>
            <p>
              {disc > 0
                ? `The equation ${sum([1, f.b, f.c], ["y²", "y", ""])} = 0 has two real solutions already. What your friend has built is no field: two numbers other than 0 have the product 0. None has the square −1.`
                : `The left side is the square of ${sum([1, f.b / 2], ["y", ""])}. So your friend has a number other than 0 with the square 0, and this is no field. None of the numbers has the square −1.`}
            </p>
          </>
        )}
      </div>
    </>
  );
}
