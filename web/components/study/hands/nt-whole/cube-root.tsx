"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { dec } from "../numbers";
import { One } from "../nt-division/parts";
import { cube } from "./field";
import { Axes, to } from "./parts";
import "./whole.css";

const own = kept({ a: 1, b: -1, c: 1 });
const GIVEN = [
  { name: "1 − θ + θ²", a: 1, b: -1, c: 1 },
  { name: "1 + θ + θ²", a: 1, b: 1, c: 1 },
  { name: "5 − 4θ", a: 5, b: -4, c: 0 },
  { name: "2", a: 2, b: 0, c: 0 },
];
/** x + yθ + zθ² as one writes it. */
function Three({ of }: { of: number[] }) {
  const parts = of.map((v, i) => ({ v, i })).filter((p) => p.v);
  if (!parts.length) return <>0</>;
  return (
    <>
      {parts.map(({ v, i }, k) => (
        <span key={i}>
          {k ? (v < 0 ? " − " : " + ") : v < 0 ? "−" : ""}
          {(Math.abs(v) !== 1 || !i) && Math.abs(v)}
          {i > 0 && "θ"}
          {i > 1 && "²"}
        </span>
      ))}
    </>
  );
}

/** A number a + bθ + cθ², θ the third root of 2: its three images in the complex plane, its norm as their product, and its inverse. */
export default function CubeRoot() {
  const { a, b, c } = own.use();
  const { N, inverse, images } = cube(a, b, c);
  const sizes = images.map(([x, y]) => Math.hypot(x, y));
  const unit = 196 / Math.max(1.25, ...sizes);
  const at = ([x, y]: number[]) => [to(230 + x * unit), to(230 - y * unit)];
  const rational = !b && !c;
  const scrub = (v: number, label: string, on: (v: number) => void) => <Scrub value={v} min={-5} max={5} px={20} label={label} on={on} />;
  const n = Math.abs(N);
  return (
    <>
      <p>
        Your number is <One>{scrub(a, "The rational part", (a) => own.set({ a }))} + {scrub(b, "How many θ", (b) => own.set({ b }))} · θ + {scrub(c, "How many θ²", (c) => own.set({ c }))} · θ²</One>, where θ³ = 2.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.a === a && g.b === b && g.c === c)} on={(i) => own.set(GIVEN[i])} label="A number to begin with" />
      <div className="duo">
        <svg viewBox="0 0 460 460" className="art art--square" role="img" aria-label="The three images of your number in the complex plane, and the circle of radius 1">
          <Axes />
          <circle cx="230" cy="230" r={to(unit)} className="guide" fill="none" />
          <text x={to(230 + unit * 0.7071 + 12)} y={to(230 + unit * 0.7071 + 20)}>1</text>
          {images.map((p, i) => {
            const [x, y] = at(p);
            return (
              <g key={i}>
                <path className="nt-side" d={`M230 230L${x} ${y}`} />
                <circle cx={x} cy={y} r={8} className={i ? "dot-b" : "dot-a"} />
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">The norm is {signed(N)}.</p>
          <p>
            {rational ? (
              N ? `A rational number has three equal images, so the norm is its third power.` : "The number 0 has the norm 0, and no inverse."
            ) : (
              <>
                The real image is {dec(images[0][0], 3)}. The two others are mirror images, each at the distance {dec(sizes[1], 3)} from 0. And {dec(images[0][0], 3)} · {dec(sizes[1], 3)} · {dec(sizes[2], 3)} is {signed(N)}, up to rounding.
              </>
            )}
          </p>
          {inverse && (
            <p>
              The inverse is {inverse.m > 1 ? "(" : ""}
              <Three of={inverse.of} />
              {inverse.m > 1 ? `) ⁄ ${inverse.m}` : ""}.{" "}
              {n === 1 ? (rational ? "" : "Your number is a unit. If one image lies outside of the circle, another must lie inside.") : inverse.m < n ? `The norm would do as a denominator, but ${inverse.m} is enough.` : "The denominator is the norm, up to the sign."}
            </p>
          )}
        </div>
      </div>
    </>
  );
}
