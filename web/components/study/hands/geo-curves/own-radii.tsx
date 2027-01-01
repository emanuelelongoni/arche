"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import type { P } from "../geo-triangle/plane";
import "../geo-triangle/triangle.css";
import { bent, changes, radius } from "./road";

/** A road from its radii: waves that the reader mixes. */
export default function OwnRadii() {
  const [a, one] = useState(0.6);
  const [b, two] = useState(0.4);
  const [w, turn] = useState(2);
  const [e, three] = useState(0);
  const rho = radius(a, b, (w * Math.PI) / 6, e);
  const way = bent(rho), end = way.at(-1)!;
  const least = Math.min(...way.map((_, k) => rho((2 * Math.PI * k) / 360)));
  const n = changes(rho), gap = Math.hypot(...end);
  const xs = way.map((p) => p[0]), ys = way.map((p) => p[1]);
  const mid: P = [(Math.min(...xs) + Math.max(...xs)) / 2, (Math.min(...ys) + Math.max(...ys)) / 2];
  const v = seen(56, mid);
  const curve = Array.from({ length: 181 }, (_, k) => `${k ? "L" : "M"}${(20 + (400 * k) / 180).toFixed(1)} ${(120 - 25 * rho((2 * Math.PI * k) / 180)).toFixed(1)}`).join("");
  return (
    <>
      <Dial id="radii-a" label={<>First wave {dec(a, 1)}</>} value={a} min={0} max={1} step={0.1} on={one} says={dec(a, 1)} />
      <Dial id="radii-b" label={<>Second wave {dec(b, 1)}</>} value={b} min={0} max={1} step={0.1} on={two} says={dec(b, 1)} />
      <Dial id="radii-w" label={<>turned by {15 * w}°</>} value={w} min={0} max={11} on={turn} says={`${15 * w} degrees`} />
      <Dial id="radii-e" label={<>Third wave {dec(e, 1)}</>} value={e} min={0} max={1} step={0.1} on={three} says={dec(e, 1)} />
      <div className="duo duo--even">
        <Sheet says="The road over one full turn">
          <path className="with" d={v.d(way, false)} />
          {gap > 0.01 && <path className="against" d={v.d([way[0], end], false)} />}
          <circle className="tick" cx={v.x(way[0])} cy={v.y(way[0])} r={6} />
          <circle className="crumb" cx={v.x(end)} cy={v.y(end)} r={5} />
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <svg viewBox="0 -10 440 160" role="img" aria-label="The radius over all directions from 0 to 360 degrees" className="art">
            <path className="hair" d="M20 120H420" />
            <path className="with" d={curve} />
          </svg>
          {least <= 1e-9 ? <p>In some direction the radius is not positive any more. This is no road of the kind that we look for.</p> : (
            <p>In one full turn the radius changes {n} times between rising and falling. {gap < 0.01 ? "The road closes." : `At the end ${dec(gap, 2)} is missing.`}</p>
          )}
        </div>
      </div>
    </>
  );
}
