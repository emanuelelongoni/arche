"use client";

import { kept } from "../kit";
import { q } from "../geo-affine/exact";
import { Name, Path, Plane, Point, Pull, Rat, type View } from "../geo-affine/plane";
import { halfway, type Pt } from "./moves";

const own = kept<{ to: Pt }>({ to: [4, 1] });
const VIEW: View = { x0: -7, y0: -7, w: 14, h: 14, u: 32 };
const half = (v: number) => <Rat v={q(Math.round(2 * v), 2)} />;

/** Two points, and all points that are halfway between them for the king. */
export default function King() {
  const { to } = own.use();
  const h = halfway(to);
  const r = h.far / 2;
  const [[a, b], [c, d]] = h.box;
  const round = (p: Pt): Pt[] => [[p[0] - r, p[1] - r], [p[0] + r, p[1] - r], [p[0] + r, p[1] + r], [p[0] - r, p[1] + r]];
  return (
    <>
      <p>Pull Q. The distance of the king is the larger of the two numbers, across and up. The squares hold all points that are not farther from P, or from Q, than half of the way.</p>
      <div className="duo">
        <Plane view={VIEW} label="Two points P and Q, a square around each, and what the squares have in common" over={(svg) => <Pull svg={svg} view={VIEW} p={to} label="The point Q" on={(to) => own.set({ to })} />}>
          {h.far > 0 && [[0, 0] as Pt, to].map((p, i) => <Path key={i} view={VIEW} p={round(p)} fill is="pale" />)}
          {h.far > 0 && !h.one && <Path view={VIEW} is="other" p={[[a, b], [c, d]]} />}
          {h.one && h.far > 0 && <circle className="geo-zero" cx={(a + 7) * 32} cy={(7 - b) * 32} r={6} />}
          <circle className="geo-point" cx={7 * 32} cy={7 * 32} r={6} />
          <Name view={VIEW} p={[0, 0]} dx={-15} dy={22}>P</Name>
          <Name view={VIEW} p={to}>Q</Name>
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {!h.far ? (
            <>
              <p className="big">Q lies on P.</p>
              <p>Pull it away.</p>
            </>
          ) : h.one ? (
            <>
              <p className="big">Here halfway is one point.</p>
              <p>
                P and Q are {h.far} apart, straight along a diagonal. Only <Point x={half(a)} y={half(b)} /> has the distance {half(r)} from both.
              </p>
            </>
          ) : (
            <>
              <p className="big">Halfway is a whole segment.</p>
              <p>
                P and Q are {h.far} apart. All points from <Point x={half(a)} y={half(b)} /> to <Point x={half(c)} y={half(d)} /> have the distance {half(r)} from both.
              </p>
              <p>So a map that keeps the distances of the king may choose where the middle goes. Pull Q until there is no choice.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
