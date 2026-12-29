"use client";

import { useRef, useState } from "react";
import { Grip, Scrub } from "../kit";
import { clamp } from "../numbers";
import { Said, round } from "../ana-shared/plot";
import { chord, type P } from "./fields";

const R = 200;
const [X, Y] = [(x: number) => 235 + R * x, (y: number) => 235 - R * y];

/** A thin double cone through a point inside a hollow ball. The near piece is small, the far one large, and they pull equally. */
export default function Hollow() {
  const [p, setP] = useState<P>([0.55, 0.3]);
  const [k, setK] = useState(2);
  const svg = useRef<SVGSVGElement>(null);
  const w = (k * Math.PI) / 12;
  const [a, b] = chord(p, w);
  const put = (x: number, y: number) => {
    const [u, v] = [Math.round(x * 20) / 20, Math.round(y * 20) / 20];
    const d = Math.hypot(u, v);
    setP(d > 0.85 ? [(0.85 * u) / d, (0.85 * v) / d] : [u, v]);
  };
  const cap = (turn: number) => {
    const ends = [-0.09, 0.09].map((e) => {
      const c = w + turn + e;
      const [l] = chord(p, c);
      return [p[0] + l * Math.cos(c), p[1] + l * Math.sin(c)];
    });
    const [[x, y], [u, v]] = ends;
    return { wedge: `M${round(X(p[0]))} ${round(Y(p[1]))}L${round(X(x))} ${round(Y(y))}A${R} ${R} 0 0 0 ${round(X(u))} ${round(Y(v))}Z`, arc: `M${round(X(x))} ${round(Y(y))}A${R} ${R} 0 0 0 ${round(X(u))} ${round(Y(v))}` };
  };
  const both = [cap(0), cap(Math.PI)];
  const [near, far] = [Math.min(a, b), Math.max(a, b)];
  return (
    <>
      <div className="duo">
        <svg ref={svg} viewBox="0 0 470 470" className="art art--square" role="group" aria-label="A hollow ball, cut through the middle, and a point inside">
          <circle className="rl-thin" fill="none" cx={235} cy={235} r={R} />
          {both.map((c, i) => (
            <g key={i}>
              <path className="rl-wash" d={c.wedge} />
              <path className="rl-a" style={{ strokeWidth: 7 }} fill="none" d={c.arc} />
            </g>
          ))}
          <path className="rl-b" d={`M${round(X(p[0] - 0.22 * Math.cos(w)))} ${round(Y(p[1] - 0.22 * Math.sin(w)))}L${round(X(p[0] + 0.22 * Math.cos(w)))} ${round(Y(p[1] + 0.22 * Math.sin(w)))}`} />
          <Grip svg={svg} x={X(p[0])} y={Y(p[1])} now={round(p[0])} min={-0.85} max={0.85} says={`${p[0].toFixed(2)} to the right and ${p[1].toFixed(2)} up`} kind="b" label="The point inside" move={(x, y) => put((x - 235) / R, (235 - y) / R)} nudge={(d, up) => put(p[0] + (up ? 0 : d * 0.05), p[1] + (up ? d * 0.05 : 0))} />
        </svg>
        <Said tall="13em">
          <p>
            The cone is turned by <Scrub value={k} min={0} max={11} label="The direction of the cone" show={(v) => `${15 * v}°`} on={setK} />.
          </p>
          <p>
            The far piece is {(far / near).toFixed(2)} times as far away, and it has {((far / near) ** 2).toFixed(2)} times the area.
          </p>
          <p className="big">Its distance makes its pull {((far / near) ** 2).toFixed(2)} times weaker. The two pulls are equal.</p>
        </Said>
      </div>
      <p className="lab">Pull the point, and turn the cone. The numbers are those of a very thin cone in space.</p>
    </>
  );
}
