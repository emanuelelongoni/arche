"use client";

import { Choose, Grip, kept } from "../kit";
import { One } from "../nt-division/parts";
import { upTo } from "../nt-division/whole";
import { ONE, ceva, num, q, same, zero, type Pt, type Q } from "./exact";
import { Dot, Line, Name, Path, Plane, Rat, X, Y, type View } from "./plane";

type Three = [Q, Q, Q];
const f = (n: number, d: number) => q(n, d);
const part = (x: Q) => Math.round(num(x) * 1000) / 1000;
const own = kept<{ t: Three }>({ t: [f(1, 4), f(1, 3), f(1, 2)] });
const GIVEN: { name: string; t: Three }[] = [
  { name: "a quarter, a third, a half", t: [f(1, 4), f(1, 3), f(1, 2)] },
  { name: "two thirds, three times", t: [f(2, 3), f(2, 3), f(2, 3)] },
  { name: "D and E outside", t: [f(-1, 2), f(4, 3), f(1, 2)] },
];
const VIEW: View = { x0: -0.1, y0: -0.1, w: 10.4, h: 10.4, u: 44 };
const T: Pt[] = [[5.2, 6.6], [3.4, 3.4], [6.8, 3.4]];
const SIDES = [[1, 2], [2, 0], [0, 1]];
const at = (i: number, t: number): Pt => {
  const [p, r] = SIDES[i].map((k) => T[k]);
  return [p[0] + t * (r[0] - p[0]), p[1] + t * (r[1] - p[1])];
};
const mass = (m: readonly number[]) => m.map((x) => (x < 0 ? `−${-x}` : x)).join(" : ");
const places = (extra: Q | null) => {
  const v = upTo(37).map((i) => q(i - 12, 12));
  if (extra && num(extra) > -1 && num(extra) < 2 && !v.some((x) => same(x, extra))) v.push(extra);
  return v.sort((a, b) => num(a) - num(b));
};

/** A triangle with a point of the reader's own on the line of each side: whether the three lines meet, and where F would have to be (`round`), and how large the triangle in the middle is (`gap`). */
export default function Cevians({ show = "round" }: { show?: "round" | "gap" }) {
  const { t } = own.use();
  const c = ceva(t);
  const put = (i: number, v: Q) => !same(v, t[i]) && own.set({ t: t.map((x, k) => (k === i ? v : x)) as Three });
  const steps = [places(null), places(null), places(c?.fits ?? null)];
  const middle = c?.corners.map((m): Pt | null => {
    const s = m[0] + m[1] + m[2];
    return s ? ([0, 1].map((k) => m.reduce((v, x, j) => v + (x / s) * T[j][k], 0)) as Pt) : null;
  });
  const letters = ["D", "E", "F"];
  const corner = t.findIndex((x) => zero(x) || same(x, ONE));
  return (
    <>
      <p>{show === "round" ? "Pull D, E and F along the lines of the sides, also beyond the corners." : "The same three points. Now look at what lies between the lines."}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.t.every((x, i) => same(x, t[i])))} on={(i) => own.set({ t: GIVEN[i].t })} label="Three points to begin with" />
      <div className="duo">
        <Plane
          view={VIEW}
          grid={false}
          label="A triangle ABC, a point on the line of each side, and the line from it to the opposite corner"
          over={(svg) =>
            [0, 1, 2].map((i) => {
              const p = at(i, num(t[i]));
              const near = (v: number) => steps[i].reduce((a, b) => (Math.abs(num(b) - v) < Math.abs(num(a) - v) ? b : a));
              const [a, b] = SIDES[i].map((k) => T[k]);
              const l = (b[0] - a[0]) ** 2 + (b[1] - a[1]) ** 2;
              return (
                <Grip
                  key={i}
                  svg={svg}
                  x={X(VIEW, p[0])}
                  y={Y(VIEW, p[1])}
                  now={part(t[i])}
                  min={part(steps[i][0])}
                  max={part(steps[i].at(-1)!)}
                  says={`${t[i].n}/${t[i].d} of the way`}
                  kind={i === 2 ? "b" : "a"}
                  label={`The point ${letters[i]}`}
                  move={(x, y) => put(i, near(((VIEW.x0 + x / VIEW.u - a[0]) * (b[0] - a[0]) + (VIEW.y0 + VIEW.h - y / VIEW.u - a[1]) * (b[1] - a[1])) / l))}
                  nudge={(d) => put(i, steps[i][steps[i].findIndex((x) => same(x, t[i])) + d] ?? t[i])}
                />
              );
            })
          }
        >
          <Path view={VIEW} p={T} fill is="pale" />
          {SIDES.map(([a, b]) => (
            <Line key={a} view={VIEW} a={T[a]} b={T[b]} is="pale" />
          ))}
          {show === "gap" && c?.inside && middle?.every(Boolean) && <Path view={VIEW} p={middle as Pt[]} fill is="other" />}
          {t.map((x, i) => (
            <Line key={i} view={VIEW} a={T[i]} b={at(i, num(x))} is={i === 2 ? "other" : undefined} />
          ))}
          {show === "round" && c?.does === "miss" && c.fits && c.sum !== 0 && <Dot view={VIEW} p={at(2, num(c.fits))} open />}
          {c?.does === "meet" && <Dot view={VIEW} p={middle![0] as Pt} r={7} />}
          {["A", "B", "C"].map((n, i) => (
            <Name key={n} view={VIEW} p={T[i]} dx={[0, -17, 17][i]} dy={[-14, 24, 24][i]}>
              {n}
            </Name>
          ))}
          {letters.map((n, i) => (
            <Name key={n} view={VIEW} p={at(i, num(t[i]))} dx={[4, 21, -21][i]} dy={[32, -6, -6][i]}>
              {n}
            </Name>
          ))}
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          {!c ? (
            <>
              <p className="big">{letters[corner]} is a corner.</p>
              <p>There one of the two masses is 0, and the ratio is 0 or has no value. The theorem leaves the corners out.</p>
            </>
          ) : show === "round" ? (
            <>
              <p className="big">{c.does === "meet" ? "The three lines meet." : c.does === "parallel" ? "The three lines are parallel." : "The three lines miss each other."}</p>
              <p>
                Once round: <Rat v={c.ratios[0]} /> · <Rat v={c.ratios[1]} /> · <Rat v={c.ratios[2]} /> = <Rat v={c.product} />.
              </p>
              <p>
                D and E ask for the masses <One>{mass(c.masses)}</One> in A, B and C.{" "}
                {c.does === "meet" ? (
                  `F is content with them. They balance in the common point.`
                ) : c.does === "parallel" ? (
                  "F is content with them. But their sum is 0, so they give a direction and no point."
                ) : !c.fits ? (
                  "In A and B they add up to 0 and have no balance point. So wherever F is, it does not fit."
                ) : (
                  <>
                    So F should be at <Rat v={c.fits} /> of the way from A to B, and it is at <Rat v={t[2]} />.{" "}
                    {!c.sum ? "There the three lines would be parallel." : num(c.fits) > -1 && num(c.fits) < 2 ? "Pull it to the open point." : "This is outside the drawing."}
                  </>
                )}
              </p>
            </>
          ) : c.inside ? (
            <>
              <p className="big">
                {zero(c.area!) ? (
                  "Nothing is left in the middle."
                ) : (
                  <>
                    In the middle: <Rat v={c.area!} /> of the whole.
                  </>
                )}
              </p>
              {zero(c.area!) ? (
                <p>
                  The three corners of the small triangle have become one point, with the masses <One>{mass(c.corners[0])}</One>.
                </p>
              ) : (
                <>
                  <p>
                    Its corners have the masses <One>{mass(c.corners[0])}</One>, then <One>{mass(c.corners[1])}</One>, and <One>{mass(c.corners[2])}</One>.
                  </p>
                  <p>
                    The three pieces round it have <Rat v={q(c.corners[0][2], c.corners[0].reduce((a, b) => a + b))} />, <Rat v={q(c.corners[1][0], c.corners[1].reduce((a, b) => a + b))} /> and <Rat v={q(c.corners[2][1], c.corners[2].reduce((a, b) => a + b))} /> of the whole. Take them away from 1.
                  </p>
                </>
              )}
            </>
          ) : (
            <>
              <p className="big">Not all three points are between the corners.</p>
              <p>For such points the formula on this page promises nothing. Pull D, E and F back to the sides of the triangle.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
