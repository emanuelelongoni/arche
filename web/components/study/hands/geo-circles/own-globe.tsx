"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { Dial, Sheet } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import "../geo-triangle/triangle.css";
import { lifted, shadow, type P } from "./round";

type S = readonly [number, number, number];
const v = seen(48);
const g = seen(105, [0, 0.12]);
const AXES: [string, S][] = [["through i and −i", [0, 1, 0]], ["through the poles", [0, 0, 1]], ["through 1 and −1", [1, 0, 0]]];
const TILT = 0.32;
/** The globe seen from the front and a little from above. */
const eye = ([x, y, t]: S): P => { const [a, b] = [0.92 * x + 0.39 * y, -0.39 * x + 0.92 * y]; return [a, t * Math.cos(TILT) + b * Math.sin(TILT)]; };
const back = ([x, y, t]: S) => (-0.39 * x + 0.92 * y) * Math.cos(TILT) - t * Math.sin(TILT) > 0;
function turned([x, y, t]: S, [a, b, c]: S, deg: number): S {
  const [k, s] = [Math.cos((deg * Math.PI) / 180), Math.sin((deg * Math.PI) / 180)];
  const d = (a * x + b * y + c * t) * (1 - k);
  return [x * k + s * (b * t - c * y) + a * d, y * k + s * (c * x - a * t) + b * d, t * k + s * (a * y - b * x) + c * d];
}
const ALL = Array.from({ length: 73 }, (_, j) => 5 * j);
const path = (points: S[]) => g.d(points.map(eye), false);

/** A globe that turns, and the shadow of one of its points. */
export default function OwnGlobe() {
  const [i, choose] = useState(0);
  const [z, put] = useState<P>([3, 0]);
  const [deg, turn] = useState(0);
  const axis = AXES[i][1];
  const first = lifted(z);
  const way = (d: number) => turned(first, axis, i ? d : -d);
  const now = way(deg);
  const w = shadow(now);
  const equator = ALL.map((d): S => [Math.cos((d * Math.PI) / 180), Math.sin((d * Math.PI) / 180), 0]);
  const plane = ([[-2.6, -1.5], [2.6, -1.5], [2.6, 1.9], [-2.6, 1.9]] as P[]).map(([x, y]): S => [0.92 * x - 0.39 * y, 0.39 * x + 0.92 * y, 0]);
  const track = ALL.map((d) => shadow(way(d)));
  const runs: P[][] = [[]];
  for (const q of track) q && Math.abs(q[0]) < 40 && Math.abs(q[1]) < 40 ? runs[runs.length - 1].push(q) : runs.push([]);
  const front = (from: number) => ALL.map(way).map((q, j, l) => (j && back(q) === !!from && back(l[j - 1]) === !!from ? path([l[j - 1], q]) : "")).join("");
  const [top, N] = [eye(now), eye([0, 0, 1])];
  // The marker of the shadow is drawn if it lies in the picture and on the piece of the plane that is drawn.
  const reach = w && (() => {
    const [a, b] = [0.92 * w[0] + 0.39 * w[1], -0.39 * w[0] + 0.92 * w[1]];
    const [x, y] = [g.x(eye([w[0], w[1], 0])), g.y(eye([w[0], w[1], 0]))];
    return Math.abs(a) <= 2.6 && b >= -1.5 && b <= 1.9 && x >= 5 && x <= 435 && y >= 5 && y <= 395;
  })();
  return (
    <>
      <Choose names={AXES.map((x) => x[0])} at={i} on={choose} label="The axis" />
      <Dial id="globe-turn" label={<>Turned by {deg}°</>} value={deg} min={0} max={360} step={5} on={turn} says={`${deg} degrees`} />
      <div className="duo duo--even">
        <Sheet says={`A globe that is cut by the plane in its equator, and a point on it. ${reach ? "The ray from the north pole through the point meets the plane in the shadow." : w ? "The ray and the shadow are left out, because the shadow lies beyond the picture." : "The point is in the north pole and has no finite shadow."}`}>
          <path className="ball" d={g.d(plane.map(eye))} />
          <circle className="rim rim--far" cx={g.x([0, 0])} cy={g.y([0, 0])} r={105} />
          <path className="hair" d={path(equator)} />
          <path className="hair hair--dash" d={path([axis.map((x) => -1.35 * x) as unknown as S, axis.map((x) => 1.35 * x) as unknown as S])} />
          <path className="with" d={front(0)} />
          <path className="with" opacity={0.35} d={front(1)} />
          {reach && <path className="against" d={g.d([N, eye([w[0], w[1], 0]), top], false)} />}
          {reach && <circle className="tick" cx={g.x(eye([w[0], w[1], 0]))} cy={g.y(eye([w[0], w[1], 0]))} r={5} />}
          <circle className="crumb" cx={g.x(N)} cy={g.y(N)} r={4} />
          <circle className="spot" cx={g.x(top)} cy={g.y(top)} r={6} />
        </Sheet>
        <Field v={v} points={[z]} names="z" step={0.5} move={(_, q) => put(q)} says="The plane with the first shadow, which can be moved, and the way of the shadow">
          <circle className="hair" cx={v.x([0, 0])} cy={v.y([0, 0])} r={v.s} />
          {runs.filter((x) => x.length > 1).map((x, j) => <path key={j} className="with" d={v.d(x, false)} />)}
          {w && <circle className="tick" cx={v.x(w)} cy={v.y(w)} r={6} />}
        </Field>
      </div>
      <div className="duo__say" aria-live="polite">
        <p>The first shadow is {dec(z[0], 1)}{z[1] ? ` ${z[1] < 0 ? "−" : "+"} ${dec(Math.abs(z[1]), 1)}i` : ""}. Now the shadow is {w && Math.hypot(...w) < 999 ? `${dec(w[0], 2)}${Math.abs(w[1]) > 0.005 ? ` ${w[1] < 0 ? "−" : "+"} ${dec(Math.abs(w[1]), 2)}i` : ""}` : "at ∞: the point is in the north pole"}.{w && !reach ? " On the left it lies beyond the picture, so it is left out there, together with its ray." : ""}</p>
        {i === 0 && <p>Each turn by 90° changes the shadow from z to (1 + z)/(1 − z). Stop at 90°, 180° and 270°.</p>}
        {i === 1 && <p>If the globe turns about the poles, the plane turns with it.</p>}
        {i === 2 && <p>The turn by 180° changes the shadow from z to 1/z.</p>}
      </div>
    </>
  );
}
