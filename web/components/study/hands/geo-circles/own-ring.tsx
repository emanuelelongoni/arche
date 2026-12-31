"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import "../geo-triangle/triangle.css";
import { by, circle, dot, len, line, ringOfSix, sub, trace, type P } from "./round";

const THREE: [string, [number, number, number]][] = [["1, 1, 12", [1, 1, 12]], ["1, 2, 2", [1, 2, 2]], ["2, 3, 6", [2, 3, 6]], ["1, 1, 1", [1, 1, 1]]];

/** The ring in the plane of its centres, and the six vectors. */
export default function OwnRing() {
  const [i, choose] = useState(0);
  const [turn, go] = useState(0);
  const [a, b, c] = THREE[i][1];
  const R = ringOfSix(1 / a, 1 / b, 1 / c, turn);
  // The centres lie in a plane that contains the upright direction. Its trace in the plane of the three centres:
  const spot = (k: number, w: readonly number[]): P => [w[1] / k, w[2] / k];
  const p = spot(R.n[0] + 0.5 * R.e[0], [0, R.n[1] + 0.5 * R.e[1], R.n[2] + 0.5 * R.e[2]]);
  const q = spot(R.n[0] - 0.5 * R.e[0], [0, R.n[1] - 0.5 * R.e[1], R.n[2] - 0.5 * R.e[2]]);
  const way = sub(q, p);
  // For three equal balls all centres lie on one upright line, and any upright plane through it will do.
  const u: P = len(way) < 1e-6 ? [1, 0] : by(1 / len(way), way);
  const flat = (k: number) => Math.abs(k) < 1e-6;
  const balls = R.rows.map((x, j) => ({ j, k: x.k, c: [dot(sub([x.w[0] / x.k, x.w[1] / x.k], p), u), x.w[2] / x.k] as P })).filter((x) => !flat(x.k));
  // A plane w·z = m/2 in the coordinates of the cut.
  const planes = R.rows.filter((x) => flat(x.k)).map((x) => { const e: P = [dot([x.w[0], x.w[1]], u), x.w[2]]; const m = R.n[3] + 2 * Math.cos(x.t) * R.e[3]; return line(e, m / 2 - (x.w[0] * p[0] + x.w[1] * p[1])); });
  const cuts = R.three.map(({ c: o, r }) => { const d = sub(o, p); const along = dot(d, u); const off = d[0] * u[1] - d[1] * u[0]; return { x: along, r: Math.sqrt(Math.max(0, r * r - off * off)) }; }).filter((x) => x.r > 1e-3);
  const good = balls.filter((x) => x.k > 0.2);
  const lo = [0, 1].map((j) => Math.min(...good.map((x) => x.c[j] - 1 / x.k), j ? 0 : Math.min(...cuts.map((x) => x.x - x.r))));
  const hi = [0, 1].map((j) => Math.max(...good.map((x) => x.c[j] + 1 / x.k), j ? 0 : Math.max(...cuts.map((x) => x.x + x.r))));
  const v = seen(Math.min(400 / (hi[0] - lo[0]), 360 / (hi[1] - lo[1])), [(lo[0] + hi[0]) / 2, (lo[1] + hi[1]) / 2]);
  // Does a circle go beyond the picture, which is 440 wide and 400 high?
  const cut = (c: P, r: number) => v.x(c) - r * v.s < -0.5 || v.x(c) + r * v.s > 440.5 || v.y(c) - r * v.s < -0.5 || v.y(c) + r * v.s > 400.5;
  const more = balls.some((x) => cut(x.c, 1 / Math.abs(x.k))) || cuts.some((x) => cut([x.x, 0], x.r));
  const s = 150 / Math.max(R.S, R.amplitude);
  const h = seen(s);
  const tips = R.rows.map((x): P => [R.amplitude * Math.cos(x.t), R.amplitude * Math.sin(x.t)]);
  const bad = R.rows.filter((x) => x.k < 1e-6).length;
  return (
    <>
      <Choose names={THREE.map((x) => x[0])} at={i} on={choose} label="One over the radius of the three balls" />
      <Dial id="ring-turn" label="Choose the starting direction" value={turn} min={0} max={360} step={5} on={go} says={`${turn} degrees`} />
      <div className="duo duo--even">
        <Sheet says="The balls of the six vectors, cut by the plane of their centres">
          {planes.map((x, j) => <path key={`plane${j}`} className="shy" d={trace(v, x)} />)}
          {balls.map((x) => <path key={x.j} className={x.k < 0 ? "shy shy--dash" : x.j === 0 ? "coin coin--last" : "coin"} d={trace(v, circle(x.c, 1 / Math.abs(x.k)))} />)}
          {cuts.map((x, j) => <path key={j} className="with" d={trace(v, circle([x.x, 0], x.r))} />)}
        </Sheet>
        <Sheet says="Six vectors in a plane, 60 degrees apart, and the dashed line of the curvature 0">
          <path className="hair" d={trace(h, circle([0, 0], R.amplitude))} />
          <path className="hair" d={h.d(tips)} />
          {tips.map((x, j) => <g key={j}><path className={j === 0 ? "against" : "with"} d={h.d([[0, 0], x], false)} /><text className="mark" x={h.x(by(1.14, x)) - 8} y={h.y(by(1.14, x)) + 6}>{dec(R.rows[j].k, 1)}</text></g>)}
          <path className="shy shy--dash" d={h.d([[-R.S, -999], [-R.S, 999]], false)} />
        </Sheet>
      </div>
      <div className="duo__say" aria-live="polite">
        <p>The curvatures of the six, rounded: {R.rows.map((x) => dec(x.k, 2)).join(", ")}. Opposite ones have the sum {dec(2 * R.S, 0)}. A positive one belongs to a ball outside of the three, 0 to a plane, and a negative one to a ball that contains the three.</p>
        {more && <p>The picture is a close-up. Some of the balls go beyond its edge.</p>}
        {planes.length > 0 && <p>{planes.length === 1 ? "The plane is drawn as a line." : "The two planes are drawn as lines."}</p>}
        <p>{bad ? `${bad === 1 ? "One of the six is" : `${bad} of the six are`} no ball outside of the three. Its vector reaches the dashed line or goes beyond it.` : "All six are balls, and the ring is closed."}</p>
        {i === 3 && <p>Turn as you like. For three equal balls at least one of the six always fails: either one is a ball that contains the three, or two are planes.</p>}
      </div>
    </>
  );
}
