"use client";

import { Choose, kept } from "../kit";
import { and } from "../nt-division/parts";
import { dec } from "../numbers";
import { Dot, Name, Path, Plane, Pull, Rat, type View } from "../geo-affine/plane";
import { q } from "../geo-affine/exact";
import { triangle, wanted, type Pt } from "./moves";

const own = kept<{ u: Pt; v: Pt }>({ u: [9, 2], v: [3, 9] });
const GIVEN: { name: string; u: Pt; v: Pt }[] = [
  { name: "a first try", u: [9, 2], v: [3, 9] },
  { name: "a small one", u: [4, 1], v: [1, 4] },
  { name: "a large one", u: [15, 4], v: [4, 15] },
];
const VIEW: View = { x0: -1, y0: -1, w: 18, h: 18, u: 25 };

/** A triangle with its corners at crossings of squared paper: how near one comes to three equal sides. */
export default function Almost() {
  const { u, v } = own.use();
  const t = triangle(u, v);
  const flat = !t.area;
  const spread = Math.max(...t.squares) - Math.min(...t.squares);
  const s = t.squares[0];
  return (
    <>
      <p>Pull two corners of the triangle from crossing to crossing. The hollow point shows where the third corner should be, for three equal sides.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String([g.u, g.v]) === String([u, v]))} on={(i) => own.set({ u: GIVEN[i].u, v: GIVEN[i].v })} label="A triangle to begin with" />
      <div className="duo">
        <Plane
          view={VIEW}
          label="A triangle on squared paper with one corner at 0"
          over={(svg) => (
            <>
              <Pull svg={svg} view={VIEW} p={u} label="The corner u" on={(u) => (u[0] || u[1]) && own.set({ u })} />
              <Pull svg={svg} view={VIEW} p={v} kind="b" label="The corner v" on={(v) => (v[0] || v[1]) && own.set({ v })} />
            </>
          )}
        >
          <Path view={VIEW} p={[[0, 0], u, v]} fill />
          <Path view={VIEW} p={[[0, 0], u, v, [0, 0]]} />
          {wanted(u).map((p, i) => (
            <Dot key={i} view={VIEW} p={p} open r={5} />
          ))}
          <Name view={VIEW} p={[0, 0]} dx={-11} dy={20}>0</Name>
          <Name view={VIEW} p={u} dy={24}>u</Name>
          <Name view={VIEW} p={v}>v</Name>
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "18em" } as React.CSSProperties}>
          <p className="big">The squares of the sides are {and(t.squares.map((x) => String(x)))}.</p>
          <p>{flat ? "The three corners lie on one line. Pull one away." : spread === 1 ? "They differ by 1. Nearer one cannot come, for they are whole numbers and never all equal." : `They differ by up to ${spread}. Can you find a triangle in which they differ by 1 only?`}</p>
          {!flat && (
            <p>
              Twice the area is the whole number {t.area}. With three equal sides, four times the area divided by |u|² would be √3 = 1.73205… Here it is <Rat v={q(2 * t.area, s)} /> = {dec((2 * t.area) / s, 5)}. It is always a fraction, and √3 is none.
            </p>
          )}
        </div>
      </div>
    </>
  );
}
