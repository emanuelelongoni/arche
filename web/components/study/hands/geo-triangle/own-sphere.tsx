"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { Dial, Sheet } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

import { by, dot, shape, sides, sub, type P, type T } from "./plane";
import { seen } from "./seen";

const v = seen(44, [0, 0]);
const FIRST: [string, P[]][] = [["3, 4, 5", [[-2, -1.5], [2, -1.5], [-2, 1.5]]], ["acute", [[0, 2.5], [-2.5, -1.5], [2, -2]]], ["on one line", [[-3, -1.5], [0, 0], [3, 1.5]]], ["two corners together", [[-2, 0], [-2, 0], [2.5, 1]]]];
const common = (m: number, n: number): number => (n ? common(n, m % n) : m);
const R = 150;
const globe = seen(R, [0, 0]);

/** The reader's triangle and its place on the sphere of shapes. */
export default function OwnSphere() {
  const [k, choose] = useState(0);
  const [ps, put] = useState<P[]>(FIRST[0][1]);
  const [turn, spin] = useState(200);
  const t = ps as unknown as T;
  const s = shape(t);
  const [f, e] = [(turn * Math.PI) / 180, 0.42];
  const eye = [Math.cos(e) * Math.cos(f), Math.cos(e) * Math.sin(f), Math.sin(e)];
  const on = (x: number, y: number, h: number) => ({ p: [-Math.sin(f) * x + Math.cos(f) * y, -Math.sin(e) * (Math.cos(f) * x + Math.sin(f) * y) + Math.cos(e) * h] as P, front: x * eye[0] + y * eye[1] + h * eye[2] > -1e-9 });
  const curve = (at: (a: number) => [number, number, number]) => {
    const out: { front: boolean; ps: P[] }[] = [];
    for (let i = 0; i <= 120; i++) {
      const q = on(...at((i * Math.PI) / 60));
      const last = out[out.length - 1];
      if (last && last.front === q.front) last.ps.push(q.p);
      else {
        if (last) last.ps.push(q.p);
        out.push({ front: q.front, ps: [q.p] });
      }
    }
    return out;
  };
  const cap = (i: number) => {
    const a = Math.PI + (i * 2 * Math.PI) / 3;
    const c = Math.sqrt(3) / 2;
    return curve((q) => [Math.cos(a) / 2 - Math.sin(a) * c * Math.cos(q), Math.sin(a) / 2 + Math.cos(a) * c * Math.cos(q), c * Math.sin(q)]);
  };
  const angles = t.map((p, i) => dot(sub(t[(i + 1) % 3], p), sub(t[(i + 2) % 3], p)));
  const [equator, three] = [curve((q) => [Math.cos(q), Math.sin(q), 0]), [0, 1, 2].map(cap)];
  const spot = s && on(s.shadow[0], s.shadow[1], s.height);
  const x = sides(t).map((l) => l * l);
  // The corners have coordinates in quarters, so these are whole numbers.
  const whole = x.map((q) => Math.round(16 * q));
  const least = whole.reduce(common) || 1;
  const flat = s && Math.abs(s.height) < 1e-9;
  // Three corners in quarters never form an equilateral triangle, so a pole is not reached. The rounded height must not say so.
  const height = !s ? "" : flat ? "0" : Math.abs(s.height) >= 0.9995 ? (s.height > 0 ? "between 0.999 and 1" : "between −1 and −0.999") : `about ${dec(s.height, 3)}`;
  const together = sides(t).findIndex((l) => l < 1e-9);
  const big = angles.findIndex((d) => d < -1e-9);
  const right = angles.findIndex((d) => Math.abs(d) < 1e-9);
  const says = !s
    ? "Three equal points have no shape."
    : together >= 0
      ? `The corners ${["b and c", "c and a", "a and b"][together]} are the same point. Here two caps touch, on the equator.`
      : flat
        ? "The three points are on one line. The place is on the equator."
        : big >= 0
          ? `The angle at ${"abc"[big]} is obtuse. The place is inside the cap of ${"abc"[big]}.`
          : right >= 0
            ? `The angle at ${"abc"[right]} is right. The place is on the edge of the cap of ${"abc"[right]}.`
            : "All three angles are acute. The place is outside the three caps.";
  return (
    <>
      <Choose names={FIRST.map((q) => q[0])} at={k} on={(i) => { choose(i); put(FIRST[i][1]); }} label="A triangle to begin with" />
      <div className="duo duo--even">
        <Field v={v} points={ps} names="abc" step={0.25} move={(i, p) => { choose(-1); put(ps.map((q, j) => (j === i ? p : q))); }} says="A triangle whose corners can be moved">
          <path className="body" d={v.d(ps)} />
        </Field>
        <div className="duo__say">
          <Sheet says={`The sphere of shapes with three round caps. ${says}`}>
            <circle className="hair" cx={globe.x([0, 0])} cy={globe.y([0, 0])} r={R} />
            {equator.map((q, i) => <path key={i} className={q.front ? "hair" : "hair hair--dash"} d={globe.d(q.ps, false)} />)}
            {three.map((c, i) => c.map((q, j) => <path key={`${i}${j}`} className={q.front ? (i === big ? "against" : "with") : "hair hair--dash"} d={globe.d(q.ps, false)} />))}
            {[0, 1, 2].map((i) => {
              const a = Math.PI + (i * 2 * Math.PI) / 3;
              const q = on(Math.cos(a), Math.sin(a), 0);
              return q.front && <text key={i} className="mark" x={globe.x(by(0.92, q.p))} y={globe.y(by(0.92, q.p)) - 8}>{"abc"[i]}</text>;
            })}
            {spot && <circle className={spot.front ? "spot" : "hair"} cx={globe.x(spot.p)} cy={globe.y(spot.p)} r={7} />}
          </Sheet>
          <Dial id="sphere-turn" label="Turn the sphere" value={turn} min={0} max={360} step={5} on={spin} says={`${turn} degrees`} />
          <div aria-live="polite">
            <p>{says}</p>
            {s && <p>Height {height}. The squares of the sides opposite to a, b, c are to each other as {whole.map((q) => q / least).join(" to ")}.{spot && !spot.front ? " The place is on the far side of the sphere." : ""}</p>}
          </div>
        </div>
      </div>
    </>
  );
}
