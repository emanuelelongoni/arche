"use client";

import { useState } from "react";
import { PROJECTIVE, TETRAHEDRON, left } from "./turned";
import { press } from "./tyre";
import "./turned.css";

type P = [number, number];
// Rounded, so that the server and the reader's machine write the same numbers.
const near = (x: number) => Math.round(x * 10) / 10;
const ring = (n: number, r: number, from: number): P[] => Array.from({ length: n }, (_, i) => [near(260 + r * Math.sin(from + (2 * Math.PI * i) / n)), near(-r * Math.cos(from + (2 * Math.PI * i) / n))]);
const mean = (...p: P[]): P => [p.reduce((s, q) => s + q[0], 0) / p.length, p.reduce((s, q) => s + q[1], 0) / p.length];
const f = (x: number) => x.toFixed(1);

// Each surface laid out flat: a polygon in the middle, and a triangle on each of its sides. The free corners stand several times.
const inner3 = ring(3, 104, Math.PI);
const outer3 = ring(3, 208, 0);
const inner5 = ring(5, 112, 0);
const outer5 = ring(5, 212, Math.PI / 5);
const FLAT = {
  tetrahedron: {
    surface: TETRAHEDRON,
    down: 232,
    height: 350,
    // The middle is abc. Beside each side lies the triangle with d.
    at: [
      { b: inner3[1], c: inner3[2], d: outer3[0] },
      { a: inner3[0], c: inner3[2], d: outer3[1] },
      { a: inner3[0], b: inner3[1], d: outer3[2] },
      { a: inner3[0], b: inner3[1], c: inner3[2] },
    ] as Record<string, P>[],
  },
  projective: {
    surface: PROJECTIVE,
    down: 218,
    height: 452,
    at: [
      ...[0, 1, 2, 3, 4].map((i) => ({ c: [260, 0], [i]: inner5[i], [(i + 1) % 5]: inner5[(i + 1) % 5] })),
      ...[0, 1, 2, 3, 4].map((i) => ({ [i]: inner5[i], [(i + 1) % 5]: inner5[(i + 1) % 5], [(i + 3) % 5]: outer5[i] })),
    ] as Record<string, P>[],
  },
};

/** An arrow that goes around the middle of a triangle. */
function Turn({ c, clock }: { c: P; clock: boolean }) {
  const r = 13;
  const at = (deg: number): P => [c[0] + r * Math.cos((deg * Math.PI) / 180), c[1] + r * Math.sin((deg * Math.PI) / 180)];
  const [from, to] = clock ? [-60, 200] : [240, -20];
  const [p, q] = [at(from), at(to)];
  const way = ((to + (clock ? 90 : -90)) * Math.PI) / 180;
  const head = [0, 2.4, -2.4].map((d) => [q[0] + (d ? 5 : 8) * Math.cos(way + d), q[1] + (d ? 5 : 8) * Math.sin(way + d)]);
  return (
    <>
      <path className="turn" d={`M${f(p[0])} ${f(p[1])}A${r} ${r} 0 1 ${clock ? 1 : 0} ${f(q[0])} ${f(q[1])}`} />
      <path className="turnhead" d={`M${head.map((h) => h.map(f).join(" ")).join("L")}Z`} />
    </>
  );
}

/** The triangles of a closed surface, each of which the reader can turn over: which edges cancel in the sum of the borders, and which are left. */
export default function Senses({ on = "tetrahedron" }: { on?: "tetrahedron" | "projective" }) {
  const { surface, down, height, at } = FLAT[on];
  const flat = on === "tetrahedron";
  const [signs, set] = useState<number[]>(() => surface.triangles.map((_, i) => (flat || i > 4 ? 1 : -1)));
  const edges = left(surface, signs);
  const rest = [...edges].filter(([, n]) => n).map(([e, n]) => (n > 0 ? e : e[1] + e[0]));
  const turn = (i: number) => set(signs.map((s, j) => (j === i ? -s : s)));
  const name = (t: string[]) => `[${t.join(", ")}]`;
  const all = rest.length === edges.size;
  return (
    <>
      <p>
        {flat
          ? "The shell of a tetrahedron, laid out flat. The corner d stands there three times. At the beginning all four signs are plus. Touch a triangle, or its sign, to turn it over."
          : "The surface with six corners, laid out flat. Each outer edge stands there twice. Touch a triangle to turn it over. Can you get rid of all the thick edges?"}
      </p>
      <div className="duo">
        <svg viewBox={`0 0 520 ${height}`} className="art art--square star" role="group" aria-label={`The surface laid out flat. ${rest.length} of its ${edges.size} edges do not cancel.`}>
          <g transform={`translate(0 ${down})`}>
            {at.map((c, i) => {
              const t = surface.triangles[i];
              const [x, y, z] = t.map((v) => c[v]);
              const clock = (y[0] - x[0]) * (z[1] - x[1]) - (z[0] - x[0]) * (y[1] - x[1]) > 0;
              return (
                <g key={i} {...press(() => turn(i))} aria-label={`Turn ${name(t)} over`}>
                  <path className="piece" d={`M${[x, y, z].map((p) => p.map(f).join(" ")).join("L")}Z`} />
                  <Turn c={mean(x, y, z)} clock={clock === signs[i] > 0} />
                </g>
              );
            })}
            {rest.flatMap((e) =>
              at
                .filter((c) => c[e[0]] && c[e[1]])
                .map((c) => [c[e[0]], c[e[1]]] as [P, P])
                .filter(([p, q], i, all) => all.findIndex(([r, s]) => r === p && s === q) === i)
                .map(([p, q], i) => {
                  const d = Math.hypot(q[0] - p[0], q[1] - p[1]);
                  const [ux, uy] = [(q[0] - p[0]) / d, (q[1] - p[1]) / d];
                  const m = mean(p, q);
                  return (
                    <g key={e + i} pointerEvents="none">
                      <path className="twice" d={`M${f(p[0] + 14 * ux)} ${f(p[1] + 14 * uy)}L${f(q[0] - 14 * ux)} ${f(q[1] - 14 * uy)}`} />
                      <path className="twicehead" d={`M${f(m[0] + 11 * ux)} ${f(m[1] + 11 * uy)}L${f(m[0] - 7 * ux - 10 * uy)} ${f(m[1] - 7 * uy + 10 * ux)}L${f(m[0] - 7 * ux + 10 * uy)} ${f(m[1] - 7 * uy - 10 * ux)}Z`} />
                    </g>
                  );
                }),
            )}
            {at
              .flatMap((c) => Object.entries(c))
              .filter(([, p], i, all) => all.findIndex(([, q]) => p === q || (p[0] === q[0] && p[1] === q[1])) === i)
              .map(([v, [x, y]], i) => {
                const m: P = [260, 0];
                const d = Math.hypot(x - m[0], y - m[1]);
                const out = d < 1 ? [20, -14] : [((x - m[0]) / d) * 17, ((y - m[1]) / d) * 17];
                return (
                  <g key={i}>
                    <circle className="dot-a" cx={x} cy={y} r={4.5} />
                    <text x={x + out[0]} y={y + out[1] + 7}>
                      {v}
                    </text>
                  </g>
                );
              })}
          </g>
        </svg>
        <div>
          {flat && (
            <p className="hands__acts" role="group" aria-label="The four signs">
              {surface.triangles.map((t, i) => (
                <button key={i} type="button" className="drill__link" aria-label={`The sign of ${name(t)} is ${signs[i] > 0 ? "plus" : "minus"}. Change it.`} onClick={() => turn(i)}>
                  {signs[i] > 0 ? "+" : "−"} {name(t)}
                </button>
              ))}
            </p>
          )}
          <div className="duo__say" aria-live="polite" style={{ "--say": flat ? "11em" : "13em" } as React.CSSProperties}>
            {!rest.length ? (
              <>
                <p className="big">Every edge cancels.</p>
                <p>{signs[0] > 0 ? "These are the signs from the formula, plus and minus in turn. On the flat map all four triangles now go round in the same sense." : "These are the signs from the formula, all turned over. The border of −[a, b, c, d] has no border either."}</p>
              </>
            ) : flat ? (
              <>
                <p className="big">
                  {rest.length === 1 ? "One edge is" : `${all ? "All six" : rest.length} edges are`} counted twice{all ? "" : `, and ${6 - rest.length} cancel`}.
                </p>
                <p>
                  On a thick edge both triangles run in the same direction. So these edges are left, each with the factor 2: {rest.map((e) => `[${e[0]}, ${e[1]}]`).join(", ")}. The border of this sum of triangles is not 0.
                </p>
              </>
            ) : (
              <>
                <p className="big">
                  {15 - rest.length} edges cancel, and {rest.length === 1 ? "one is" : `${rest.length} are`} left, each twice.
                </p>
                <p>
                  So the sum of the borders is 2x, where x runs once along each thick edge. Then x has no border itself: it is a cycle, and 2x is a border.
                </p>
                <p>You will not get rid of x. Whichever triangles you turn over, the class of x is that of w. It is never 0.</p>
              </>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
