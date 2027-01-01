"use client";

import { Choose, kept } from "../kit";
import { dec } from "../numbers";
import { Arrow, Dot, Line, Name, Path, Plane, Pull, type View } from "../geo-affine/plane";
import { differences, hull, inPolygon, nearest, type Pt } from "./convex";

type Two = { a: Pt; b: Pt; kind: number };
const own = kept<Two>({ a: [3, 3], b: [8, 7], kind: 0 });
const KINDS: { name: string; a: Pt[]; b: Pt[]; from: [Pt, Pt] }[] = [
  { name: "a triangle and a square", a: [[-2, -1], [2, -1], [0, 2]], b: [[-1, -1], [1, -1], [1, 1], [-1, 1]], from: [[3, 3], [8, 7]] },
  { name: "two triangles", a: [[-2, -1], [1, -2], [0, 2]], b: [[-1, -1], [2, 0], [-1, 2]], from: [[3, 6], [8, 4]] },
  { name: "a moon and a point", a: [[-2, -3], [3, -3], [-1, 0], [3, 3], [-2, 3]], b: [[0, 0]], from: [[5, 5], [6, 5]] },
];
const VIEW: View = { x0: 0, y0: 0, w: 11, h: 11, u: 40 };
const DIFF: View = { x0: -11, y0: -11, w: 22, h: 22, u: 20 };
const move = (s: Pt[], p: Pt) => s.map((x): Pt => [x[0] + p[0], x[1] + p[1]]);

/** Two sets to pull, and beside them the set M of all differences b − a with the point 0: the nearest point of M gives a wall. */
export default function Fence() {
  const { a, b, kind } = own.use();
  const K = KINDS[kind];
  const [A, B] = [move(K.a, a), move(K.b, b)];
  const moon = kind === 2;
  const H = hull(differences(A, B));
  const M = moon ? A.map((p): Pt => [B[0][0] - p[0], B[0][1] - p[1]]) : H;
  const n = nearest(H);
  const common = inPolygon(M, [0, 0]);
  const wall = n.zero !== "inside";
  // the direction u: towards the nearest point, or across the edge on which 0 lies
  const u: Pt = n.zero === "outside" ? n.p : n.edge ? [n.edge[0][1] - n.edge[1][1], n.edge[1][0] - n.edge[0][0]] : [0, 1];
  const dot = (p: Pt) => p[0] * u[0] + p[1] * u[1];
  const mid = (Math.max(...A.map(dot)) + Math.min(...B.map(dot))) / 2;
  const l = dot(u) || 1;
  const at: Pt = [(mid * u[0]) / l, (mid * u[1]) / l];
  const far = Math.hypot(...n.p);
  return (
    <>
      <p>Pull the two sets. The second drawing shows M, the set of all differences from a point of A to a point of B, and the point 0.</p>
      <Choose names={KINDS.map((k) => k.name)} at={kind} on={(i) => own.set({ kind: i, a: KINDS[i].from[0], b: KINDS[i].from[1] })} label="Two sets" />
      <div className="geo-pair">
        <Plane
          view={VIEW}
          label="Two sets A and B, and a wall between them if there is one"
          over={(svg) => (
            <>
              <Pull svg={svg} view={VIEW} p={a} edge={1} label="The set A" on={(a) => own.set({ a })} />
              <Pull svg={svg} view={VIEW} p={b} edge={1} kind="b" label="The set B" on={(b) => own.set({ b })} />
            </>
          )}
        >
          <Path view={VIEW} p={A} fill />
          {B.length > 1 && <Path view={VIEW} p={B} fill is="other" />}
          {wall && <Line view={VIEW} a={at} b={[at[0] - u[1], at[1] + u[0]]} is="goal" />}
          <Name view={VIEW} p={a} dx={-18} dy={4}>
            A
          </Name>
          <Name view={VIEW} p={b} dx={20} dy={4}>
            B
          </Name>
        </Plane>
        <Plane view={DIFF} grid={false} axes label="The set M of the differences, and the point 0">
          <Path view={DIFF} p={M} fill />
          {wall && n.zero === "outside" && (
            <>
              <Line view={DIFF} a={n.p} b={[n.p[0] - u[1], n.p[1] + u[0]]} is="dash" />
              <Arrow view={DIFF} a={[0, 0]} b={n.p} />
            </>
          )}
          <Dot view={DIFF} p={[0, 0]} r={5} />
          <Name view={DIFF} p={[0, 0]} dx={-13} dy={22}>
            0
          </Name>
          <Name view={DIFF} p={M.reduce((s, p): Pt => [s[0] + p[0] / M.length, s[1] + p[1] / M.length], [0, 0])} dx={0} dy={6}>
            M
          </Name>
        </Plane>
      </div>
      <div className="duo__say geo-below" aria-live="polite" style={{ "--say": "7.3em" } as React.CSSProperties}>
        <p className="big">{n.zero === "outside" ? "There is a wall, with room on both sides." : wall ? "There is a wall, but no room." : "There is no wall."}</p>
        <p>
          {n.zero === "outside"
            ? `The nearest point of ${moon ? "the hull of M" : "M"} is ${dec(far, 2)} away from 0. This arrow is the direction u, and the wall stands at right angles to it, in the middle of the gap.${moon && !common ? " The moon is not convex, but here its hull does not contain the point either." : ""}`
            : n.zero === "border"
              ? common
                ? "The two sets touch, so 0 is in M, on its border. They have a common point, and the theorem promises nothing. Here a wall exists all the same, and both sets touch it."
                : "The point stands just between the horns. It is not in the moon, but the wall touches both."
              : common
                ? "The two sets have a common point, so 0 is in M. No direction u other than 0 is suitable, for M has points on every side of 0."
                : "The point is not in the moon, so 0 is not in M. But M goes round 0, for the moon is not convex. A line through or beside the point always has parts of the moon on both sides."}
        </p>
      </div>
    </>
  );
}
