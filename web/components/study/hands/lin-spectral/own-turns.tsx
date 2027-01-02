"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { dec } from "../numbers";
import { short } from "../lin-svd/short";
import { say } from "../lin-det/parts";
import { after, axisOf, put, turn, type V3 } from "./plane2";
import "./own-turns.css";

/** "about ", if `v` is not the number that is written with `n` places. */
const about = (v: number, n: number) => (Math.abs(v - Number(v.toFixed(n))) > 1e-6 ? "about " : "");

/** Two turns of the ball: about which axis, and by how many degrees. */
const own = kept<{ p: 0 | 1 | 2; q: 0 | 1 | 2; a: number; b: number }>({ p: 2, q: 0, a: 90, b: 90 });
const R = 165;
// Looked at from the front, a little from the right and from above. The x-axis points to the reader.
const [EAST, NORTH, NEAR]: V3[] = [[-0.5, 0.866, 0], [-0.296, -0.171, 0.94], [0.814, 0.47, 0.342]];
const dot = (a: V3, b: V3) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const eye = (v: V3) => ({ x: 240 + R * dot(v, EAST), y: 205 - R * dot(v, NORTH), front: dot(v, NEAR) >= 0 });
const AXES = ["x", "y", "z"];
const long = (v: V3, k: number) => v.map((x) => x * k) as V3;
const MARK: V3 = [0.62, 0.71, 0.33];
const LEN = Math.hypot(...MARK);

/** The path of a point during a turn about one of the axes. */
const track = (v: V3, axis: 0 | 1 | 2, deg: number) => Array.from({ length: 31 }, (_, i) => put(turn(axis, (deg * i) / 30), v));
function Path({ of, kind }: { of: V3[]; kind: string }) {
  const parts: { front: boolean; d: string[] }[] = [];
  of.map(eye).forEach(({ x, y, front }) => {
    if (parts.at(-1)?.front !== front) {
      parts.at(-1)?.d.push(`${x.toFixed(1)} ${y.toFixed(1)}`);
      parts.push({ front, d: [] });
    }
    parts.at(-1)!.d.push(`${x.toFixed(1)} ${y.toFixed(1)}`);
  });
  return parts.map((p, i) => (p.d.length > 1 ? <path key={i} className={`orbit orbit-${kind}`} data-behind={!p.front || undefined} d={`M${p.d.join("L")}`} /> : null));
}

/** Two turns of a ball of the reader's own, and the single turn that does the same. */
export default function OwnTurns() {
  const { p, q, a, b } = own.use();
  const first = turn(p, a);
  const both = after(turn(q, b), first);
  const got = axisOf(both);
  const back = axisOf(after(first, turn(q, b)));
  const start = long(MARK, 1 / LEN);
  const mid = put(first, start);
  const ends = got && [got.u, long(got.u, -1)].map(eye);
  const which = (k: "p" | "q", label: string) => <Choose names={AXES.map((x) => <i key={x}>{x}</i>)} at={own.use()[k]} on={(i) => own.set({ [k]: i as 0 | 1 | 2 })} label={label} />;
  const deg = (k: "a" | "b", label: string) => <Scrub value={{ a, b }[k]} min={-180} max={180} step={15} px={12} label={label} show={(n) => `${signed(n)}°`} on={(n) => own.set({ [k]: n })} />;
  const trace = both[0][0] + both[1][1] + both[2][2];
  const same = got && back && Math.abs(Math.abs(dot(got.u, back.u)) - 1) < 1e-9 && (got.deg === 180 || Math.sign(dot(got.u, back.u)) > 0);
  return (
    <>
      <div className="turns__set">
        <p>First by {deg("a", "Degrees of the first turn")} about</p>
        {which("p", "Axis of the first turn")}
        <p>then by {deg("b", "Degrees of the second turn")} about</p>
        {which("q", "Axis of the second turn")}
      </div>
      <div className="duo">
        <svg viewBox="0 0 480 410" className="art art--square" role="img" aria-label={got ? `A ball, and the axis of the two turns together through (${got.u.map((x) => short(x)).join(", ")})` : "A ball. Every point is back in its place"}>
          <circle className="ball" cx={240} cy={205} r={R} />
          {[0, 1, 2].map((i) => {
            const e = [0, 1, 2].map((j) => (i === j ? 1 : 0)) as V3;
            const [s, t] = [eye(e), eye(long(e, 1.2))];
            return (
              <g key={i}>
                <path className="axis" d={`M240 205L${t.x.toFixed(1)} ${t.y.toFixed(1)}`} />
                <circle className="ball__pole" cx={s.x} cy={s.y} r={3.5} />
                <text className="cap" x={t.x + (t.x - 240) * 0.05} y={t.y + (t.y - 205) * 0.05 + 7}>
                  {AXES[i]}
                </text>
              </g>
            );
          })}
          <Path of={track(start, p, a)} kind="1" />
          <Path of={track(mid, q, b)} kind="2" />
          {ends && <path className="ball__axis" d={`M${ends[0].x} ${ends[0].y}L${ends[1].x} ${ends[1].y}`} />}
          {ends?.map((e, i) => <circle key={i} className="ball__end" data-behind={!e.front || undefined} cx={e.x} cy={e.y} r={8} />)}
          {[start, mid, put(both, start)].map((v, i) => {
            const e = eye(v);
            return <circle key={i} className={`ball__mark ball__mark-${i}`} data-behind={!e.front || undefined} cx={e.x} cy={e.y} r={7 - i} />;
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {got ? (
            <>
              <p className="big">One turn by {about(got.deg, 0)}{dec(got.deg, 0)}° does the same.</p>
              <p>
                Its axis goes through {got.u.some((x) => about(x, 2)) && "about "}({got.u.map((x) => short(x)).join(", ")}) and the opposite point. The trace of the matrix is {about(trace, 2)}{short(trace)}, and this is 1 + 2 cos <i>t</i> for the angle <i>t</i> of this turn.
              </p>
              <p>
                {p === q || a % 360 === 0 || b % 360 === 0
                  ? "This one was to be expected: both turns had the same axis, or one of them did nothing."
                  : same
                    ? "In the other order one gets the same turn."
                    : `In the other order the angle is the same, but the axis goes through ${back!.u.some((x) => about(x, 2)) ? "about " : ""}(${back!.u.map((x) => short(x)).join(", ")}).`}
              </p>
            </>
          ) : (
            <>
              <p className="big">Every point is back in its place.</p>
              <p>The two turns undo each other. The identity has no single axis: every line through the centre stays.</p>
            </>
          )}
          <p className="lab">The coloured paths are those of one point, in the first and in the second turn.</p>
        </div>
      </div>
    </>
  );
}
