"use client";

import { Choose, kept } from "../kit";
import { mul, num, q, type Pt } from "../geo-affine/exact";
import { Line, Name, Path, Plane, Pull, Rat, type View } from "../geo-affine/plane";
import { line, over } from "./glass";
import "./projective.css";

const own = kept<{ p: Pt; r: Pt }>({ p: [-4, 3], r: [2, -1] });
const GIVEN: { name: string; p: Pt; r: Pt }[] = [
  { name: "on both sides", p: [-4, 3], r: [2, -1] },
  { name: "both in the glass", p: [1, 3], r: [3, 1] },
  { name: "rising", p: [-3, -2], r: [3, 2] },
];
const VIEW: View = { x0: -7, y0: -5, w: 14, h: 10, u: 50 };

/** The line of the glass plane through two points of the reader's own, beside the straight one. */
export default function ThroughTwo() {
  const { p, r } = own.use();
  const same = String(p) === String(r);
  const l = same ? null : line([q(p[0]), q(p[1])], [q(r[0]), q(r[1])]);
  const bent = l && !("x" in l) && l.m.n < 0n ? l : null;
  const path: Pt[] = l && !("x" in l) ? [-9, 0, 9].map((x) => [x, num(over(l, q(x)))]) : l ? [[p[0], -9], [p[0], 9]] : [];
  const both = p[0] <= 0 && r[0] <= 0 ? "Both points are outside the glass, and between them the line is straight." : p[0] >= 0 && r[0] >= 0 ? "Both points are in the glass, and between them the line is straight." : "Between the two points it bends, and the straight line, dashed, misses the place where it enters.";
  return (
    <>
      <p>Pull P and Q. The line through them in the glass plane is drawn, and the straight one is dashed.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String([g.p, g.r]) === String([p, r]))} on={(i) => own.set({ p: GIVEN[i].p, r: GIVEN[i].r })} label="Two points to begin with" />
      <Plane
        view={VIEW}
        square={false}
        label="Two points and the line of the glass plane through them"
        over={(svg) => (
          <>
            <Pull svg={svg} view={VIEW} p={p} label="The point P" on={(p) => own.set({ p })} />
            <Pull svg={svg} view={VIEW} p={r} label="The point Q" on={(r) => own.set({ r })} />
          </>
        )}
      >
        <rect className="geo-glass" x={350} y={0} width={350} height={500} />
        {bent && <Line view={VIEW} a={p} b={r} is="dash" />}
        {l && <Path view={VIEW} p={path} />}
        {bent && Math.abs(num(bent.b)) < 5 && <circle className="geo-open" cx={350} cy={(5 - num(bent.b)) * 50} r={6} />}
        <Name view={VIEW} p={p}>P</Name>
        <Name view={VIEW} p={r}>Q</Name>
      </Plane>
      <div className="duo__say geo-below" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
        {!l ? (
          <>
            <p className="big">P and Q are the same point.</p>
            <p>Many lines go through it. Pull the points apart.</p>
          </>
        ) : "x" in l ? (
          <>
            <p className="big">The line is upright.</p>
            <p>The glass does nothing to it.</p>
          </>
        ) : !bent ? (
          <>
            <p className="big">{l.m.n ? "The line rises, and it is straight." : "The line is level, and it is straight."}</p>
            <p>
              Its slope is <Rat v={l.m} /> on both sides.
            </p>
          </>
        ) : (
          <>
            <p className="big">
              The slope is <Rat v={l.m} />, and <Rat v={mul(l.m, q(2))} /> in the glass.
            </p>
            <p>
              It enters the glass at the height <Rat v={l.b} />. {both}
            </p>
          </>
        )}
      </div>
    </>
  );
}
