"use client";

import { Choose, kept } from "../kit";
import { clamp } from "../numbers";
import { bent, num, prism, type Pt, type Q } from "./exact";
import { Line, Name, Path, Plane, Pull, Rat, nums, type View } from "./plane";

const own = kept<{ a: Pt; b: Pt; c: Pt; to: number }>({ a: [-4, -1], b: [-1, 1], c: [-3, 3], to: 1 });
const GIVEN: { name: string; a: Pt; b: Pt; c: Pt; to: number }[] = [
  { name: "over the axis", a: [-4, -1], b: [-1, 1], c: [-3, 3], to: 1 },
  { name: "not over it", a: [-6, -1], b: [-3, 1], c: [-5, 3], to: -4 },
  { name: "with rising sides only", a: [-5, -2], b: [-4, 1], c: [-1, 3], to: 0 },
];
const VIEW: View = { x0: -7, y0: -4.5, w: 14, h: 9, u: 50 };
const NAMES = ["A", "B", "C"];

/** The figure with three parallel lines in the plane whose falling lines bend at the axis: the reader pulls A, B, C and A′, and the page says whether it closes. */
export default function BentFigure() {
  const { a, b, c, to } = own.use();
  const pts = [a, b, c];
  const level = new Set(pts.map((p) => p[1])).size < 3;
  const f = level ? null : prism(a, b, c, to);
  const piece = (p: [Q, Q], r: [Q, Q], m: Q | null): Pt[] => {
    const v = [nums(p), nums(r)].sort((x, y) => x[0] - y[0]);
    if (!m || v[0][0] >= 0 || v[1][0] <= 0) return v;
    return [v[0], bent(p, m, 1)[1], v[1]];
  };
  const [ab, ac, bc] = f?.sides ?? [];
  const across = f ? [...pts, ...f.images.map(nums)].some((p) => p[0] < 0) && [...pts, ...f.images.map(nums)].some((p) => p[0] > 0) : false;
  const falls = [ab, ac, bc].some((m) => m && m.n < 0n);
  const slopeOf = (m?: Q | null) => (m ? <>the slope <Rat v={m} /></> : <>no slope, they stand upright</>);
  const out = f?.images.some((p) => Math.abs(num(p[0])) > 7);
  return (
    <>
      <p>In this plane every falling line bends at the axis. Pull A, B and C, and pull A′ along its line. B′ and C′ are found by the parallels to AB and to AC.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String([g.a, g.b, g.c, g.to]) === String([a, b, c, to]))} on={(i) => own.set({ a: GIVEN[i].a, b: GIVEN[i].b, c: GIVEN[i].c, to: GIVEN[i].to })} label="A figure to begin with" />
      <Plane
        view={VIEW}
        square={false}
        label="Two triangles between three horizontal lines, in the plane with bent lines"
        over={(svg) => (
          <>
            {(["a", "b", "c"] as const).map((k, i) => (
              <Pull key={k} svg={svg} view={VIEW} p={pts[i]} label={`The point ${NAMES[i]}`} on={(p) => own.set({ [k]: p })} />
            ))}
            <Pull svg={svg} view={VIEW} p={[to, a[1]]} min={-6} max={6} kind="b" label="The point A′" on={(p) => own.set({ to: clamp(p[0], -6, 6) })} />
          </>
        )}
      >
        <path className="axis" d={`M${7 * VIEW.u} 0V${9 * VIEW.u}`} />
        {pts.map((p, i) => (
          <Line key={i} view={VIEW} a={[0, p[1]]} b={[1, p[1]]} is="pale" />
        ))}
        {f && (
          <>
            {[[0, 1, ab], [0, 2, ac]].map(([i, j, m]) => (
              <g key={String(j)}>
                <Path view={VIEW} p={piece(f.points[i as number], f.points[j as number], m as Q | null)} />
                <Path view={VIEW} p={piece(f.images[i as number], f.images[j as number], m as Q | null)} />
              </g>
            ))}
            <Path view={VIEW} is="other" p={piece(f.points[1], f.points[2], bc!)} />
            <Path view={VIEW} is="other" p={piece(f.images[1], f.images[2], f.back)} />
            {f.images.slice(1).map((p, i) => (
              <circle key={i} className="geo-open" r={7} cx={(num(p[0]) + 7) * VIEW.u} cy={(4.5 - num(p[1])) * VIEW.u} />
            ))}
          </>
        )}
        {pts.map((p, i) => (
          <Name key={i} view={VIEW} p={p} dx={-19} dy={-9}>
            {NAMES[i]}
          </Name>
        ))}
        {f?.images.map((p, i) => (
          <Name key={i} view={VIEW} p={nums(p)} dx={i ? 21 : -21} dy={-10}>
            {NAMES[i]}′
          </Name>
        ))}
      </Plane>
      <div className="duo__say geo-below" aria-live="polite" style={{ "--say": "7.3em" } as React.CSSProperties}>
        {!f ? (
          <>
            <p className="big">Two of the points are at the same height.</p>
            <p>The figure needs three different parallel lines. Pull one of the points up or down.</p>
          </>
        ) : (
          <>
            <p className="big">{f.closes ? "The figure closes." : "The figure does not close."}</p>
            <p>
              On the left of the axis the line BC has {slopeOf(bc)}, and the line B′C′ has {slopeOf(f.back)}.{" "}
              {!f.closes ? "The sides that rise are not bent, and those that fall are. So the parallels to AB and AC carry B and C to places that do not fit together." : !across ? "Everything lies on one side of the axis, where the lines are straight as usual." : !falls ? "Here no side falls, so no bent line was used. This does not show that the figure always closes." : "Here it happens to fit. One figure that closes proves nothing for the others."}
              {out && " Some of the points lie outside the drawing."}
            </p>
          </>
        )}
      </div>
    </>
  );
}
