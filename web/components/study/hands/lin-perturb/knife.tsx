"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { circle, cut, dot, type V3 } from "./forms";
import "./knife.css";

/** The eye: to the right, up, and towards the reader. */
const [RIGHT, UP, TO]: V3[] = [
  [0.848, -0.53, 0],
  [-0.195, -0.312, 0.93],
  [0.493, 0.7885, 0.368],
].map((v) => v.map((x) => x / Math.hypot(...v))) as V3[];
const S = 52;
const [CX, CY] = [230, 150];
const seen = (v: V3): [number, number] => [CX + S * dot(v, RIGHT), CY - S * dot(v, UP)];
const n1 = (x: number) => x.toFixed(1);
/** The ellipse with two half-axes given as vectors of space, as a path. */
const ring = (a: V3, b: V3) =>
  Array.from({ length: 73 }, (_, i) => {
    const t = (i * Math.PI) / 36;
    const [x, y] = seen([0, 1, 2].map((k) => a[k] * Math.cos(t) + b[k] * Math.sin(t)) as V3);
    return `${i ? "L" : "M"}${n1(x)} ${n1(y)}`;
  }).join("");
const along = (axes: V3, k: number): V3 => [0, 1, 2].map((i) => (i === k ? axes[k] : 0)) as V3;
/** The border of the solid, as the eye sees it: its furthest points in every direction of the paper. */
function border(axes: V3) {
  return (
    Array.from({ length: 73 }, (_, i) => {
      const t = (i * Math.PI) / 36;
      const d = RIGHT.map((r, k) => axes[k] * (r * Math.cos(t) + UP[k] * Math.sin(t))) as V3;
      const l = Math.hypot(...d);
      const [x, y] = seen(d.map((c, k) => (c * axes[k]) / l) as V3);
      return `${i ? "L" : "M"}${n1(x)} ${n1(y)}`;
    }).join("") + "Z"
  );
}
/** Where the handle is on the paper, for a normal, and back. The handle is always on the reader's side. */
const flat = (n: V3): [number, number] => {
  const s = dot(n, TO) < 0 ? -1 : 1;
  return [s * dot(n, RIGHT), s * dot(n, UP)];
};
function normal(x: number, y: number): V3 {
  const l = Math.hypot(x, y);
  const [p, q] = l > 1 ? [x / l, y / l] : [x, y];
  const h = Math.sqrt(Math.max(0, 1 - p * p - q * q));
  const v = [0, 1, 2].map((i) => p * RIGHT[i] + q * UP[i] + h * TO[i]);
  const s = Math.hypot(...v);
  return v.map((c) => c / s) as V3;
}
const HANDLE = 128;

const own = kept<{ axes: V3; n: V3 }>({ axes: [3, 2, 1], n: normal(0.35, 0.62) });
const CUTS: { name: string; n: (a: V3) => V3 }[] = [
  { name: "a slanting cut", n: () => normal(0.35, 0.62) },
  { name: "along the two longer axes", n: (a) => [0, 1, 2].map((i) => (i === order(a)[2] ? 1 : 0)) as V3 },
  { name: "along the two shorter axes", n: (a) => [0, 1, 2].map((i) => (i === order(a)[0] ? 1 : 0)) as V3 },
  { name: "a circle", n: circle },
];
const order = (a: V3) => [0, 1, 2].sort((p, q) => a[q] - a[p]);

/** An ellipsoid of the reader's own, and a knife through its centre. */
export default function Knife() {
  const { axes, n } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const { long, short, a, b } = cut(axes, n);
  const [first, mid, last] = order(axes).map((i) => axes[i]);
  const round = Math.abs(long - short) < 5e-4;
  const [hx, hy] = flat(n);
  const same = (m: V3) => Math.abs(Math.abs(dot(m, n)) - 1) < 1e-9;
  const axis = (k: number, name: string) => <Scrub value={axes[k]} min={0.5} max={3} step={0.5} px={22} label={name} show={(v) => (v % 1 ? `${Math.floor(v) || ""}½` : v)} on={(v) => own.set({ axes: axes.map((o, i) => (i === k ? v : o)) as V3 })} />;
  const put = (x: number, y: number) => own.set({ n: normal(x, y) });
  const R = 44;
  const true_ = (r: number, s: number) => <ellipse cx={230} cy={150} rx={r * R} ry={s * R} />;
  return (
    <div className="knife">
      <p>
        Pull the handle, and the knife turns with it. The half-axes of the solid are {axis(0, "First half-axis")}, {axis(1, "Second half-axis")} and {axis(2, "Third half-axis")}.
      </p>
      <Choose names={CUTS.map((c) => c.name)} at={CUTS.findIndex((c) => same(c.n(axes)))} on={(i) => own.set({ n: CUTS[i].n(axes) })} label="A way to hold the knife" />
      <div className="duo duo--even">
        <svg ref={svg} viewBox="0 0 460 300" className="art art--square" role="group" aria-label={`An ellipsoid, cut through its centre. The cut has the half-axes ${dec(long)} and ${dec(short)}`}>
          <path className="knife__skin" d={border(axes)} />
          {[[0, 1], [0, 2], [1, 2]].map(([i, j]) => (
            <path key={`${i}${j}`} className="knife__ring" d={ring(along(axes, i), along(axes, j))} />
          ))}
          <path className="knife__cut" d={ring(a, b) + "Z"} />
          <path className="knife__stem" d={`M${CX} ${CY}L${n1(CX + hx * HANDLE)} ${n1(CY - hy * HANDLE)}`} />
          <Grip
            svg={svg}
            x={+n1(CX + hx * HANDLE)}
            y={+n1(CY - hy * HANDLE)}
            now={Math.round((Math.acos(clamp(Math.abs(n[2]), 0, 1)) * 180) / Math.PI)}
            min={0}
            max={90}
            says={`The cut has the half-axes ${dec(long)} and ${dec(short)}`}
            kind="a"
            label="The handle of the knife"
            move={(x, y) => put((x - CX) / HANDLE, (CY - y) / HANDLE)}
            nudge={(d, upright) => (upright ? put(hx, hy + d * 0.04) : put(hx + d * 0.04, hy))}
          />
        </svg>
        <svg viewBox="0 0 460 300" className="art art--square" role="img" aria-label="The cut in its true shape, with a circle whose radius is the middle half-axis">
          <g className="knife__cut">{true_(long, short)}</g>
          <circle className="knife__mid" cx={230} cy={150} r={mid * R} />
          <path className="hop hop-a" d={`M230 150H${n1(230 + long * R)}`} />
          <path className="hop hop-b" d={`M230 150V${n1(150 - short * R)}`} />
          <text x={230} y={294}>
            the cut in its true shape
          </text>
        </svg>
      </div>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p className="big">{round ? `A circle with the radius ${dec(long)}.` : `The cut has the half-axes ${dec(long)} and ${dec(short)}.`}</p>
        <p>
          {first === last
            ? "Your solid is a ball. Every cut through the centre is the same circle."
            : `The longer one lies between ${mid} and ${first}, the shorter one between ${last} and ${mid}. The broken circle has the radius ${mid}, the middle half-axis of the solid. ${
                round ? "The cut lies exactly on it." : long - mid < 5e-4 ? "The cut touches it from inside." : mid - short < 5e-4 ? "The cut touches it from outside." : "The cut reaches beyond it in one direction and stays within it in another."
              }`}
        </p>
      </div>
    </div>
  );
}
