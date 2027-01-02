"use client";

import { Choose, kept } from "../kit";
import { apply, fixed, through, type Pt } from "./exact";
import { Dot, Line, Name, Path, Plane, Point, Pull, Rat, nums, type View } from "./plane";

const own = kept<{ a: Pt; b: Pt; c: Pt; s: Pt }>({ a: [4, 0], b: [4, 2], c: [2, 0], s: [-3, -3] });
const GIVEN: { name: string; a: Pt; b: Pt; c: Pt }[] = [
  { name: "a small plan, turned", a: [4, 0], b: [4, 2], c: [2, 0] },
  { name: "twice as large", a: [-1, -2], b: [7, -2], c: [-1, 6] },
  { name: "a mirror", a: [0, 0], b: [0, 4], c: [4, 0] },
  { name: "a shift", a: [2, 1], b: [6, 1], c: [2, 5] },
];
const VIEW: View = { x0: -5, y0: -4.5, w: 13, h: 12, u: 36 };
const SHAPE: Pt[] = [[0, 0], [4, 0], [0, 4]];

/** An affine map of the plane to itself, given by the images of three points that the reader pulls: which points stay, and where repeated steps lead. */
export default function Stays() {
  const { a, b, c, s } = own.use();
  const f = through(a, b, c, 4, 4);
  const r = fixed(f);
  const m = [f.l, f.m].map((v) => v.map((x) => Number(x.n) / Number(x.d)));
  const walk: Pt[] = [s];
  for (let i = 0; i < 40; i++) {
    const [x, y] = walk[i];
    const to: Pt = [a[0] + m[0][0] * x + m[1][0] * y, a[1] + m[0][1] * x + m[1][1] * y];
    if (Math.abs(to[0]) > 1e5 || Math.abs(to[1]) > 1e5) break;
    walk.push(to);
  }
  const one = r.kind === "one" ? nums(r.p) : null;
  const away = (p: Pt) => (one ? Math.hypot(p[0] - one[0], p[1] - one[1]) : 0);
  const end = away(walk[walk.length - 1]);
  const begin = away(s);
  const step = nums(apply(f, { n: BigInt(s[0]), d: 1n }, { n: BigInt(s[1]), d: 1n }));
  return (
    <>
      <p>Your map sends the pale triangle to the triangle A′B′C′. Pull its corners, and pull the light point from which one starts.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String([g.a, g.b, g.c]) === String([a, b, c]))} on={(i) => own.set({ a: GIVEN[i].a, b: GIVEN[i].b, c: GIVEN[i].c })} label="A map to begin with" />
      <div className="duo">
        <Plane
          view={VIEW}
          label="A triangle, its image, and the points that stay"
          over={(svg) => (
            <>
              <Pull svg={svg} view={VIEW} p={a} label="The image A′" on={(a) => own.set({ a })} />
              <Pull svg={svg} view={VIEW} p={b} label="The image B′" on={(b) => own.set({ b })} />
              <Pull svg={svg} view={VIEW} p={c} label="The image C′" on={(c) => own.set({ c })} />
              <Pull svg={svg} view={VIEW} p={s} kind="b" label="The start" on={(s) => own.set({ s })} />
            </>
          )}
        >
          <Path view={VIEW} p={SHAPE} fill is="pale" />
          <Path view={VIEW} p={[a, b, c]} fill />
          <Path view={VIEW} is="other" p={walk.slice(0, 13)} />
          {walk.slice(1, 13).map((p, i) => (
            <circle key={i} className="geo-tip" data-is="other" r={3.4} cx={Math.round((p[0] - VIEW.x0) * VIEW.u * 10) / 10} cy={Math.round((VIEW.y0 + VIEW.h - p[1]) * VIEW.u * 10) / 10} />
          ))}
          {r.kind === "line" && <Line view={VIEW} is="goal" a={nums(r.p)} b={[nums(r.p)[0] + nums(r.v)[0], nums(r.p)[1] + nums(r.v)[1]]} />}
          {one && <Dot view={VIEW} p={one} r={7} />}
          {SHAPE.map((p, i) => (
            <Name key={i} view={VIEW} p={p} dx={-13} dy={22}>
              {"ABC"[i]}
            </Name>
          ))}
          {[a, b, c].map((p, i) => (
            <Name key={i} view={VIEW} p={p} dx={19} dy={-13}>
              {"ABC"[i]}′
            </Name>
          ))}
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "16em" } as React.CSSProperties}>
          {r.kind === "one" ? (
            <>
              <p className="big">
                One point stays: <Point x={<Rat v={r.p[0]} />} y={<Rat v={r.p[1]} />} />.
              </p>
              <p>The linear part moves every shift except 0, so there cannot be a second one.</p>
              <p>
                {begin === 0
                  ? "You start just there, and go nowhere."
                  : end < begin / 1000
                    ? "The steps from your start lead to it."
                    : end > begin * 1000
                      ? "The steps from your start run away from it. The equation finds it all the same."
                      : "The steps from your start have not come near it after forty times. The equation finds it all the same."}
              </p>
            </>
          ) : r.kind === "line" ? (
            <>
              <p className="big">A whole line stays.</p>
              <p>The linear part keeps the shifts along this line, and one point of it stays. So each of its points does.</p>
            </>
          ) : r.kind === "all" ? (
            <>
              <p className="big">Every point stays.</p>
              <p>Three points that are not on one line stay where they are. So this is the identity.</p>
            </>
          ) : (
            <>
              <p className="big">No point stays.</p>
              <p>
                The linear part keeps some shift other than 0, so the theorem promises no fixed point. Your start goes to <Point x={step[0]} y={step[1]} />, and no other start does better.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
