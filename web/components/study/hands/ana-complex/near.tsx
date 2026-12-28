"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { Arrow, Axes, Board, plane } from "../ana-plane/parts";
import { num, type Pair } from "../ana-plane/two";
import { FNS, about, at, degrees, long, seen } from "./steps";

const STEPS: Pair[] = [[1, 0], [0, 1], at(45)];
const KINDS = ["a", "b", "c"] as const;
const NAMES = [
  <>z²</>,
  <>e<sup>z</sup></>,
  <>z² z̄</>,
  <>z<sup>5</sup>⁄|z|<sup>4</sup></>,
].map((n, i) => <span key={i}>{n}</span>);
/** With as many decimals as it takes to tell a small number from 0. Below 1e-9 it is an error of rounding. */
const fine = (v: number) => (Math.abs(v) < 1e-9 ? "0" : num(v, Math.max(2, Math.ceil(-Math.log10(Math.abs(v))) + 1)));
/** The number p + iq in the usual spelling. */
const z2 = ([p, q]: Pair, spell: (v: number) => string = (v) => num(v)) => {
  const [x, y] = [spell(p), spell(q)];
  const i = y === "1" ? "i" : y === "−1" ? "−i" : `${y}i`;
  if (y === "0") return x;
  return x === "0" ? i : `${x} ${y.startsWith("−") ? "−" : "+"} ${i.replace("−", "")}`;
};

/** The same with "about" where decimals are left out. */
const told = (z: Pair) => (z.some((v) => about(v) !== num(v)) ? "about " : "") + z2(z);

/** A small circle of steps round a point, and what a function makes of it, enlarged as much as the circle was small. */
export default function Near() {
  const [{ f, z, zoom }, set] = useState({ f: 0, z: [1, 0.5] as Pair, zoom: 0 });
  const [left, right] = [useRef<SVGSVGElement>(null), useRef<SVGSVGElement>(null)];
  const fn = FNS[f];
  const r = 0.5 * 10 ** -zoom;
  const images = STEPS.map((h) => seen(fn, z, h, r));
  const ring = Array.from({ length: 145 }, (_, i) => seen(fn, z, at(i * 2.5), r));
  const p = plane(230, 200, 100);
  const longest = Math.max(...ring.map(long));
  const q = plane(230, 200, 165 / longest);
  const parts = fn.parts(z);
  const zero = z[0] === 0 && z[1] === 0;
  const [a, b] = parts ?? [[0, 0], [0, 0]];
  const [x, y] = p.at(z);
  const go = (u: number, v: number) => set((s) => ({ ...s, z: [clamp(Math.round(u * 4) / 4, -1.5, 1.5), clamp(Math.round(v * 4) / 4, -1.5, 1.5)] }));
  const verdict = !parts
    ? ["no derivative at all.", "The step to the right stays as it is, and so does the step upwards: the two equations hold. But the step between them, in grey, goes backwards, however close you come. While h goes round once, its image goes round five times."]
    : long(b) > 0
      ? ["no complex derivative here.", `The second number is ${told(b)}, and not 0. The derivative does not take the step upwards to the image of the step to the right, turned by a quarter.`]
      : long(a) > 0
        ? [`the complex derivative is ${told(a)}.`, `Every small step is multiplied by nearly this number: turned by ${about(degrees(a), 0)}° and stretched by ${about(long(a))}. As the length of the steps goes to 0, the angle between green and brown tends to a right one, and grey tends to the direction half way between them.`]
        : f === 0
          ? ["the complex derivative is 0.", `The closer you come, the shorter all images are in comparison with the steps: now they have ${fine(longest)} times their length. And the right angle between green and brown has become a straight one.`]
          : ["the complex derivative is 0, at this one point.", `The closer you come, the shorter all images are in comparison with the steps: now they have ${fine(longest)} times their length. At every point beside it there is no complex derivative.`];
  return (
    <>
      <p>Choose a function, and pull the point. On the left you see small steps from it, enlarged so that one can see their directions. On the right you see what becomes of them, in a scale of its own that always fills the picture.</p>
      <Choose names={NAMES} at={f} on={(i) => set((s) => ({ ...s, f: i }))} label="The function" />
      <div className="duo duo--even">
        <Board box={left} label={`The point ${z2(z)} with small steps, enlarged`} over={<Grip svg={left} x={x} y={y} now={z[0]} min={-1.5} max={1.5} says={z2(z)} kind="a" label="The point z" move={(u, v) => go(...p.back(u, v))} nudge={(d, up) => (up ? go(z[0], z[1] + d / 4) : go(z[0] + d / 4, z[1]))} />}>
          <Axes p={p} />
          <path className="pl-line" d={`${p.path(Array.from({ length: 72 }, (_, i) => { const [u, v] = at(i * 5, 0.5); return [z[0] + u, z[1] + v]; }))}Z`} />
          {STEPS.map((h, i) => (
            <Arrow key={i} p={p} from={z} to={[z[0] + h[0] / 2, z[1] + h[1] / 2]} kind={KINDS[i]} />
          ))}
        </Board>
        <Board box={right} label={`Their images, divided by the length of the steps. The step to the right gives ${z2(images[0], fine)}, the step upwards ${z2(images[1], fine)}`}>
          <path className="pl-fill" d={q.path(ring)} />
          {images.map((h, i) => (
            <Arrow key={i} p={q} to={h} kind={KINDS[i]} />
          ))}
          <circle cx={230} cy={200} r={5} className="pl-speck" />
        </Board>
      </div>
      <p className="hands__acts">
        <span className="lab">The true length of the steps is {dec(r, zoom + 1)}.</span>
        <button type="button" className="drill__link" disabled={zoom === 3} onClick={() => set((s) => ({ ...s, zoom: s.zoom + 1 }))}>
          Ten times closer
        </button>
        <button type="button" className="drill__link" disabled={zoom === 0} onClick={() => set((s) => ({ ...s, zoom: s.zoom - 1 }))}>
          Back
        </button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        <p className="big">
          At {z2(z)}: {verdict[0]}
        </p>
        <p>
          {zoom === 0 && !(zero && f !== 1) ? "Come closer first, for these steps are not small. " : ""}
          {verdict[1]}
        </p>
      </div>
    </>
  );
}
