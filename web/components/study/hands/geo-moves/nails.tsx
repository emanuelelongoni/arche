"use client";

import { kept, signed } from "../kit";
import { dec } from "../numbers";
import { Dot, Name, Path, Plane, Pull, type View } from "../geo-affine/plane";
import { corner, type Pt } from "./moves";
import "./moves.css";

const own = kept<{ p: Pt }>({ p: [2, 6] });
const [A, B]: Pt[] = [[-5, 0], [5, 0]];
const VIEW: View = { x0: -8, y0: -7, w: 16, h: 14, u: 28 };

/** Two nails and a corner P to pull: the angle at P, and the inner product that knows on which side of the circle P is. */
export default function Nails() {
  const { p } = own.use();
  const c = corner(p, A, B);
  const foot = Math.round(c.foot[0]);
  const between = foot > -5 && foot < 5;
  return (
    <>
      <p>The nails A and B are 10 apart. Pull P, and look for places with a right angle.</p>
      <div className="duo">
        <Plane view={VIEW} label="Two nails, the point P, and the circle whose diameter is AB" over={(svg) => <Pull svg={svg} view={VIEW} p={p} kind="b" label="The point P" on={(p) => own.set({ p })} />}>
          <circle className="geo-round" strokeDasharray={c.inner === 0 ? undefined : "3 7"} cx={8 * 28} cy={7 * 28} r={5 * 28} />
          <Path view={VIEW} p={[A, B]} is="pale" />
          <Path view={VIEW} p={[p, [p[0], 0]]} is="dash" />
          <Path view={VIEW} p={[A, p, B]} />
          <Dot view={VIEW} p={A} />
          <Dot view={VIEW} p={B} />
          <Name view={VIEW} p={A} dx={-16} dy={20}>A</Name>
          <Name view={VIEW} p={B} dy={20}>B</Name>
          <Name view={VIEW} p={p}>P</Name>
          {p[1] !== 0 && <Name view={VIEW} p={[p[0], 0]} dx={10} dy={p[1] > 0 ? 20 : -8}>F</Name>}
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          <p className="big">{c.none ? "P is at a nail." : p[1] === 0 ? "P is on the line of the nails." : c.inner === 0 ? "A right angle." : `The angle is ${Math.round(c.angle) === 90 ? dec(c.angle, 1) : Math.round(c.angle)}°.`}</p>
          <p>
            The inner product of the shifts from P to A and to B is {signed(c.inner)}. It is |PM|² − 25, where M is the middle of AB: {p[0] * p[0] + p[1] * p[1]} − 25.
          </p>
          <p>
            {c.none
              ? "One of the shifts is 0. So there is no angle here, although the product is 0."
              : p[1] === 0
                ? "There is no triangle."
                : c.inner === 0
                  ? `P is on the circle. The height |PF| is ${Math.abs(p[1])}, and its square is |AF| · |FB| = ${foot + 5} · ${5 - foot}.`
                  : c.inner < 0
                    ? "It is negative, so P is inside of the circle, and the angle is larger than a right one."
                    : `It is positive, so P is outside of the circle, and the angle is smaller than a right one.${between ? "" : " Here F is not even between the nails."}`}
          </p>
        </div>
      </div>
    </>
  );
}
