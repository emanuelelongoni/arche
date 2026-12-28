"use client";

import { useRef } from "react";
import { Choose, Grip, Scrub, kept } from "../kit";
import { clamp, dec } from "../numbers";
import { dot, type V3 } from "./forms";
import { border, shadow, size, vector, type C, type Tri } from "./range";
import "./shadow.css";

/** The eye: to the right, up, and towards the reader. */
const [RIGHT, UP, TO]: V3[] = [
  [0.848, 0.53, 0],
  [-0.195, 0.312, 0.93],
  [0.493, -0.7885, 0.368],
].map((v) => v.map((x) => x / Math.hypot(...v))) as V3[];
const n1 = (x: number) => +x.toFixed(1);
const [CX, CY, R] = [170, 160, 118];
const S = 45;
const X = (v: number) => n1(170 + S * v);
const Y = (v: number) => n1(160 - S * v);
/** Circles on the sphere, of equal height and through the two poles. */
const round = Array.from({ length: 49 }, (_, i) => (i * Math.PI) / 24);
const WIRE: V3[][] = [
  ...[-0.6, 0, 0.6].map((z) => round.map((t): V3 => [Math.sqrt(1 - z * z) * Math.cos(t), Math.sqrt(1 - z * z) * Math.sin(t), z])),
  ...[0, 1, 2].map((k) => round.map((t): V3 => [Math.sin(t) * Math.cos((k * Math.PI) / 3), Math.sin(t) * Math.sin((k * Math.PI) / 3), Math.cos(t)])),
];
const GIVEN: { name: string; m: Tri }[] = [
  { name: "one entry 2", m: { a: [0, 0], d: [0, 0], b: 2 } },
  { name: "two eigenvalues", m: { a: [1.5, 0.5], d: [-1.5, -0.5], b: 1.5 } },
  { name: "a normal matrix", m: { a: [1, 1], d: [-1, -0.5], b: 0 } },
  { name: "both to the left", m: { a: [-1, 0], d: [-0.5, 0], b: 3 } },
];
const own = kept<{ m: Tri; p: V3 }>({ m: GIVEN[0].m, p: [0.6, 0, 0.8] });
const half = (v: number) => clamp(Math.round(v * 2) / 2, -2, 2);
const show = (x: number) => dec(x, Math.abs(x * 100 - Math.round(x * 100)) < 1e-7 && Math.abs(x * 2 - Math.round(x * 2)) < 1e-9 ? (Math.abs(x % 1) < 1e-9 ? 0 : 1) : 2);
const complex = ([x, y]: C) => (Math.abs(y) < 5e-3 ? show(x) : Math.abs(x) < 5e-3 ? `${show(y)}i` : `${show(x)} ${y < 0 ? "−" : "+"} ${show(Math.abs(y))}i`);

/** What stands before numbers that are shown rounded. */
const round2 = (...x: number[]) => (x.some((t) => Math.abs(t * 100 - Math.round(t * 100)) > 1e-7) ? "about " : "");

/** The complex lines through 0 in C² as points of a sphere, and the values of a matrix as its shadow. */
export default function Shadow() {
  const { m, p } = own.use();
  const [ball, flat] = [useRef<SVGSVGElement>(null), useRef<SVGSVGElement>(null)];
  const front = dot(p, TO) >= 0;
  const seen = (v: V3): string => `${n1(CX + R * dot(v, RIGHT))} ${n1(CY - R * dot(v, UP))}`;
  const [px, py] = [dot(p, RIGHT), dot(p, UP)];
  const put = (x: number, y: number) => {
    const l = Math.max(1, Math.hypot(x, y));
    const [s, t] = [x / l, y / l];
    const h = Math.sqrt(Math.max(0, 1 - s * s - t * t)) * (front ? 1 : -1);
    own.set({ p: [0, 1, 2].map((i) => s * RIGHT[i] + t * UP[i] + h * TO[i]) as V3 });
  };
  const value = shadow(m, p);
  const [v1, v2] = vector(p);
  const { long, short, right } = size(m);
  const same = m.a[0] === m.d[0] && m.a[1] === m.d[1];
  const move = (key: "a" | "d") => (x: number, y: number) => own.set({ m: { ...m, [key]: [half((x - 170) / S), half((160 - y) / S)] } });
  const nudge = (key: "a" | "d") => (s: number, up: boolean) => own.set({ m: { ...m, [key]: [half(m[key][0] + (up ? 0 : s / 2)), half(m[key][1] + (up ? s / 2 : 0))] } });
  return (
    <div className="shadow">
      <p>
        The matrix has the rows ({complex(m.a)}, <Scrub value={m.b} min={0} max={3} step={0.5} px={22} label="The entry above the diagonal" on={(b) => own.set({ m: { ...m, b } })} />) and (0, {complex(m.d)}). Move the point on the sphere, or the two eigenvalues in the plane{same ? ", which lie on each other here" : ""}. The lines in the plane are the shadows of those on the sphere.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => JSON.stringify(g.m) === JSON.stringify(m))} on={(i) => own.set({ m: GIVEN[i].m })} label="A matrix to begin with" />
      <div className="duo duo--even">
        <svg ref={ball} viewBox="0 0 340 320" className="art art--square" role="group" aria-label="The sphere. Each point belongs to the multiples of one vector">
          <circle className="shadow__skin" cx={CX} cy={CY} r={R} />
          {WIRE.map((w, i) => (
            <path key={i} className="shadow__wire" d={"M" + w.map(seen).join("L")} />
          ))}
          <text x={CX} y={CY - R * UP[2] - 12}>
            (1, 0)
          </text>
          <text x={CX} y={CY + R * UP[2] + 24}>
            (0, 1)
          </text>
          <Grip svg={ball} x={n1(CX + R * px)} y={n1(CY - R * py)} now={+p[2].toFixed(2)} min={-1} max={1} says={`The value there is ${complex(value)}`} kind="b" label="The point on the sphere" move={(x, y) => put((x - CX) / R, (CY - y) / R)} nudge={(s, up) => put(px + (up ? 0 : s * 0.06), py + (up ? s * 0.06 : 0))} />
        </svg>
        <svg ref={flat} viewBox="0 0 340 320" className="art art--square" role="group" aria-label={`The values in the plane of the complex numbers. The value of the chosen vector is ${complex(value)}`}>
          <path className="axis" d="M5 160H335M170 5V315" />
          <path className="shadow__all" d={"M" + border(m).map(([x, y]) => `${X(x)} ${Y(y)}`).join("L") + "Z"} />
          {WIRE.map((w, i) => (
            <path key={i} className="shadow__wire" d={"M" + w.map((v) => shadow(m, v)).map(([x, y]) => `${X(x)} ${Y(y)}`).join("L")} />
          ))}
          <Grip svg={flat} x={X(m.d[0])} y={Y(m.d[1])} now={m.d[0]} min={-2} max={2} says={`The eigenvalue ${complex(m.d)}`} kind="a" label="The second eigenvalue" move={move("d")} nudge={nudge("d")} />
          <Grip svg={flat} x={X(m.a[0])} y={Y(m.a[1])} now={m.a[0]} min={-2} max={2} says={`The eigenvalue ${complex(m.a)}`} kind="a" label="The first eigenvalue" move={move("a")} nudge={nudge("a")} />
          <circle className="shadow__now" cx={X(value[0])} cy={Y(value[1])} r={6.5} />
        </svg>
      </div>
      <p>
        <button type="button" className="btn" onClick={() => own.set({ p: p.map((x, i) => x - 2 * dot(p, TO) * TO[i]) as V3 })}>
          {front ? "to the back of the sphere" : "to the front of the sphere"}
        </button>
      </p>
      <div className="duo__say" aria-live="polite" style={{ "--say": "9em" } as React.CSSProperties}>
        <p className="big">The value is {round2(...value)}{complex(value)}.</p>
        <p>
          The point on the sphere belongs to the vector ({complex(v1)}, {complex(v2)}) and its multiples of length 1{round2(...v1, ...v2) && ", with rounded numbers"}.{" "}
          {m.b === 0
            ? same
              ? "This matrix is a multiple of the identity, and all unit vectors have the same value."
              : "The shadow is only the segment between the two eigenvalues."
            : same
              ? `The shadow is a disc with the radius ${round2(short)}${show(short)} around the only eigenvalue.`
              : `The shadow is an ellipse with its interior, with the half-axes ${round2(long)}${show(long)} and ${round2(short)}${show(short)}. Where in it do the two eigenvalues lie?`}{" "}
          The largest real part of a value is {round2(right)}{show(right)}.
        </p>
      </div>
    </div>
  );
}
