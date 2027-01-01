"use client";

import { Choose, kept, signed } from "../kit";
import { Dot, Line, Name, Plane, Pull, type View } from "../geo-affine/plane";
import type { Pt } from "../geo-affine/exact";
import { cross, low, none, type V } from "./lines";
import "../geo-between/between.css";

const own = kept<{ p: Pt; r: Pt; s: Pt }>({ p: [-2, 2], r: [3, 1], s: [1, -3] });
const GIVEN: { name: string; p: Pt; r: Pt; s: Pt }[] = [
  { name: "a triangle", p: [-2, 2], r: [3, 1], s: [1, -3] },
  { name: "three points of a line", p: [-2, 3], r: [1, 0], s: [3, -2] },
  { name: "a line through 0", p: [-2, -1], r: [4, 2], s: [2, -3] },
];
const VIEW: View = { x0: -2.6, y0: -2.6, w: 5.2, h: 5.2, u: 70 };
const LETTERS = ["P", "Q", "R"];
const names = (v: V) => `[${v.map(signed).join(" : ")}]`;

/** Three points on one sheet and the three lines with the same numbers on another: a joining line here is a common point there. */
export default function TwoSheets() {
  const { p, r, s } = own.use();
  const pts = [p, r, s];
  // the point at (x/2, y/2) is [x : y : 2], and the line with these numbers is xX + yY + 2Z = 0
  const three = pts.map(([x, y]): V => [x, y, 2]);
  const at = cross(three[0], three[1]);
  const same = none(at);
  const on = at.reduce((t, x, i) => t + x * three[2][i], 0) === 0;
  const half = ([x, y]: Pt): Pt => [x / 2, y / 2];
  const two = ([x, y]: Pt): [Pt, Pt] | null => {
    const n = x * x + y * y;
    return n ? [[(-2 * x) / n, (-2 * y) / n], [(-2 * x) / n - y, (-2 * y) / n + x]] : null;
  };
  const meet: Pt | null = at[2] ? [at[0] / at[2], at[1] / at[2]] : null;
  return (
    <>
      <p>Pull the points P, Q and R on the left. On the right you see the lines p, q and r with the same three numbers.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String([g.p, g.r, g.s]) === String(pts))} on={(i) => own.set({ p: GIVEN[i].p, r: GIVEN[i].r, s: GIVEN[i].s })} label="Three points to begin with" />
      <div className="geo-pair">
        <Plane
          view={VIEW}
          axes
          label="Three points, and the line through P and Q"
          over={(svg) => (
            <>
              {(["p", "r", "s"] as const).map((k, i) => (
                <Pull key={k} svg={svg} view={VIEW} step={0.5} edge={0.3} p={half(pts[i])} kind={i === 2 ? "b" : "a"} label={`The point ${LETTERS[i]}`} on={(x) => own.set({ [k]: [2 * x[0], 2 * x[1]] })} />
              ))}
            </>
          )}
        >
          {!same && <Line view={VIEW} a={half(p)} b={half(r)} is="goal" />}
          {pts.map((x, i) => (
            <Name key={i} view={VIEW} p={half(x)}>
              {LETTERS[i]}
            </Name>
          ))}
        </Plane>
        <Plane view={VIEW} axes grid={false} label="Three lines, and the common point of p and q">
          {pts.map((x, i) => {
            const l = two(x);
            return l && <Line key={i} view={VIEW} a={l[0]} b={l[1]} is={i === 2 ? "other" : undefined} />;
          })}
          {!same && meet && <Dot view={VIEW} p={meet} r={8} />}
          {pts.map((x, i) => {
            const l = two(x);
            return (
              l && (
                <Name key={i} view={VIEW} p={l[0]} dx={9} dy={-9}>
                  {"pqr"[i]}
                </Name>
              )
            );
          })}
        </Plane>
      </div>
      <div className="duo__say geo-below" aria-live="polite" style={{ "--say": "10.5em" } as React.CSSProperties}>
        {same ? (
          <>
            <p className="big">P and Q are the same point.</p>
            <p>So p and q are the same line. Pull the points apart.</p>
          </>
        ) : (
          <>
            <p className="big">Both answers are {names(low(at))}.</p>
            <p>
              Left it is the line through P and Q, that is, the numbers of its equation. Right it is the common point of p and q{!meet ? ", and this lies at infinity: the lines are parallel." : Math.max(Math.abs(meet[0]), Math.abs(meet[1])) > 2.6 ? ", and this lies outside of the drawing." : "."}
            </p>
            <p>{on ? "R lies on the line on the left. So the line r goes through the point on the right." : "R does not lie on the line on the left. So the line r misses the point on the right."}{pts.some(([x, y]) => !x && !y) && " The point 0 is [0 : 0 : 1], and its line z = 0 is the one at infinity."}</p>
          </>
        )}
      </div>
    </>
  );
}
