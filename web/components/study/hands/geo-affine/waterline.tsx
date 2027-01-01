"use client";

import { Choose, kept, signed } from "../kit";
import { and } from "../nt-division/parts";
import { num, ratio, water, type Pt } from "./exact";
import { Dot, Line, Name, Path, Plane, Pull, Rat, outside, type View } from "./plane";

const own = kept<{ u: Pt; v: Pt }>({ u: [1, 4], v: [9, 7] });
const GIVEN: { name: string; u: Pt; v: Pt }[] = [
  { name: "through two sides", u: [1, 4], v: [9, 7] },
  { name: "over the triangle", u: [1, 8], v: [4, 10] },
  { name: "level with B and C", u: [1, 4], v: [7, 5] },
];
const VIEW: View = { x0: 0, y0: 0, w: 11, h: 11, u: 42 };
const T: [Pt, Pt, Pt] = [[5, 8], [2, 3], [8, 4]];
const far = 40;

/** A triangle and a waterline to pull by two points: the heights of the corners, the places on the three lines, and the product. */
export default function Waterline() {
  const { u, v } = own.use();
  const same = u[0] === v[0] && u[1] === v[1];
  const [l, r] = u[0] < v[0] || (u[0] === v[0] && u[1] > v[1]) ? [u, v] : [v, u];
  const w = same ? null : water(T, l, r);
  const names = ["D", "E", "F"];
  const sides = ["BC", "CA", "AB"];
  const place = (i: number, t: number): Pt => [0, 1].map((k) => T[(i + 1) % 3][k] + t * (T[(i + 2) % 3][k] - T[(i + 1) % 3][k])) as Pt;
  const [dx, dy] = [r[0] - l[0], r[1] - l[1]];
  const n = Math.hypot(dx, dy) || 1;
  const ends: Pt[] = [
    [l[0] - (far * dx) / n, l[1] - (far * dy) / n],
    [r[0] + (far * dx) / n, r[1] + (far * dy) / n],
  ];
  const deep = ends.map(([x, y]): Pt => [x + (far * dy) / n, y - (far * dx) / n]);
  const missing = w ? w.at.findIndex((t) => !t) : -1;
  return (
    <>
      <p>Pull the two points on the surface of the water.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String([g.u, g.v]) === String([u, v]))} on={(i) => own.set({ u: GIVEN[i].u, v: GIVEN[i].v })} label="A waterline to begin with" />
      <div className="duo">
        <Plane
          view={VIEW}
          label="A triangle ABC in water, with the points where the surface cuts the lines through its sides"
          over={(svg) => (
            <>
              <Pull svg={svg} view={VIEW} p={u} label="The first point of the surface" on={(u) => own.set({ u })} />
              <Pull svg={svg} view={VIEW} p={v} label="The second point of the surface" on={(v) => own.set({ v })} />
            </>
          )}
        >
          {!same && <Path view={VIEW} p={[...ends, deep[1], deep[0]]} fill />}
          <Path view={VIEW} p={T} fill is="other" />
          {sides.map((s, i) => (
            <Line key={s} view={VIEW} a={T[(i + 1) % 3]} b={T[(i + 2) % 3]} is="pale" />
          ))}
          {!same && <Line view={VIEW} a={l} b={r} />}
          {w && w.corner < 0 && w.at.map((t, i) => t && <Dot key={i} view={VIEW} p={place(i, num(t))} open />)}
          {["A", "B", "C"].map((n, i) => (
            <Name key={n} view={VIEW} p={T[i]} dx={[0, -14, 14][i]} dy={[-12, 24, 24][i]}>
              {n}
            </Name>
          ))}
          {w && w.corner < 0 && w.at.map((t, i) => t && (
            <Name key={i} view={VIEW} p={place(i, num(t))} dx={18} dy={22}>
              {names[i]}
            </Name>
          ))}
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "18.5em" } as React.CSSProperties}>
          {!w ? (
            <>
              <p className="big">One point does not make a line.</p>
              <p>Pull the two points apart.</p>
            </>
          ) : w.corner >= 0 ? (
            <>
              <p className="big">{"ABC"[w.corner]} is just at the surface.</p>
              <p>Its height is 0. Then two of the three points D, E and F fall into this corner, and the theorem leaves this out.</p>
            </>
          ) : (
            <>
              <p className="big">
                The surface cuts {w.crossed ? "two sides" : "no side"} between {w.crossed ? "their" : "its"} corners.
              </p>
              <p>The heights of A, B and C are as <span style={{ whiteSpace: "nowrap" }}>{w.heights.map(signed).join(" : ")}</span>.</p>
              {missing >= 0 ? (
                <p>
                  {sides[missing][0]} and {sides[missing][1]} have the same height. So their line never comes to the surface, and there is no point {names[missing]}. The theorem needs three points. {outside(VIEW, w.at.flatMap((t, i) => (t ? [{ name: names[i], p: place(i, num(t)) }] : [])))}
                </p>
              ) : (
                <>
                  <p>
                    So the ratios for D, E and F are {and(w.at.map((t) => <Rat v={ratio(t!)} />))}. Their product is {signed(-1)}, as for every such line.
                  </p>
                  <p>{w.at.filter((t) => t!.n < 0n || t!.n > t!.d).length === 1 ? "One ratio is negative, since one point is outside its side." : "All three ratios are negative, since all three points are outside."} {outside(VIEW, w.at.map((t, i) => ({ name: names[i], p: place(i, num(t!)) })))}</p>
                </>
              )}
            </>
          )}
        </div>
      </div>
    </>
  );
}
