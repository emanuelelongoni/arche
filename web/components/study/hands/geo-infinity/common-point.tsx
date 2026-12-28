"use client";

import { Choose, Scrub, kept, signed } from "../kit";
import { q, type Pt } from "../geo-affine/exact";
import { Dot, Line, Path, Plane, Rat, type View } from "../geo-affine/plane";
import { common, low, type V } from "./lines";

type L = [number, number, number];
const own = kept<{ one: L; two: L }>({ one: [2, -1, 1], two: [2, -1, -5] });
const GIVEN: { name: string; one: L; two: L }[] = [
  { name: "parallel", one: [2, -1, 1], two: [2, -1, -5] },
  { name: "crossing", one: [1, 1, 5], two: [2, -1, 1] },
  { name: "crossing behind you", one: [1, 1, -2], two: [2, -1, 1] },
  { name: "from left to right", one: [0, 1, 2], two: [0, 1, 5] },
];
const GROUND: View = { x0: -6, y0: -6, w: 12, h: 12, u: 37 };
const GLASS: View = { x0: -3, y0: -4, w: 6, h: 6, u: 74 };
/** Two points of ax + by = c on the ground, if it is a line there. */
const ground = ([a, b, c]: L): [Pt, Pt] | null => {
  const l = a * a + b * b;
  if (!l) return null;
  const p: Pt = [(a * c) / l, (b * c) / l];
  return [p, [p[0] - b, p[1] + a]];
};
/** On the glass y = 1 the point [h : x : y] is x/y across and h/y below the horizon: aX + b = cH. */
const glass = ([a, b, c]: L): [Pt, Pt] | null => (c ? [[0, -b / c], [1, -(a + b) / c]] : a ? [[-b / a, 0], [-b / a, 1]] : null);
const names = (v: V) => `[${v.map(signed).join(" : ")}]`;

/** Two lines on the ground with coefficients of the reader's own, their pictures on the glass, and their common point. */
export default function CommonPoint() {
  const { one, two } = own.use();
  const r = common(one, two);
  const at = "at" in r ? r.at : null;
  const seen = at && at[2] ? ([at[1] / at[2], -at[0] / at[2]] as Pt) : null;
  const line = (k: "one" | "two", n: string) => {
    const l = own.now()[k];
    const put = (i: number) => (v: number) => own.set({ [k]: l.map((x, j) => (j === i ? v : x)) });
    const v = k === "one" ? one : two;
    return (
      <span style={{ whiteSpace: "nowrap" }}>
        <Scrub value={v[0]} min={-5} max={5} label={`The number before x in the ${n} line`} on={put(0)} /> <i>x</i> + <Scrub value={v[1]} min={-5} max={5} label={`The number before y in the ${n} line`} on={put(1)} /> <i>y</i> = <Scrub value={v[2]} min={-7} max={7} label={`The number before h in the ${n} line`} on={put(2)} /> <i>h</i>
      </span>
    );
  };
  const infinite = [one, two].map((l) => !l[0] && !l[1] && !!l[2]);
  return (
    <>
      <p>
        Your lines are {line("one", "first")} and {line("two", "second")}. Left you see the ground from above, with your place in the middle. Right is the glass, with the horizon.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String([g.one, g.two]) === String([one, two]))} on={(i) => own.set({ one: GIVEN[i].one, two: GIVEN[i].two })} label="Two lines to begin with" />
      <div className="geo-pair">
        <Plane view={GROUND} axes label="The two lines on the ground, seen from above">
          {[one, two].map((l, i) => {
            const p = ground(l);
            return p && <Line key={i} view={GROUND} a={p[0]} b={p[1]} is={i ? "other" : undefined} />;
          })}
          {at && at[0] !== 0 && <Dot view={GROUND} p={[at[1] / at[0], at[2] / at[0]]} r={7} />}
        </Plane>
        <Plane view={GLASS} grid={false} label="The pictures of the two lines on the glass, and the horizon">
          <Path view={GLASS} is="pale" fill p={[[-9, 0], [9, 0], [9, -9], [-9, -9]]} />
          <Path view={GLASS} is="goal" p={[[-9, 0], [9, 0]]} />
          {[one, two].map((l, i) => {
            const p = glass(l);
            return p && <Line key={i} view={GLASS} a={p[0]} b={p[1]} is={i ? "other" : undefined} />;
          })}
          {seen && <Dot view={GLASS} p={seen} r={7} />}
        </Plane>
      </div>
      <div className="duo__say geo-below" aria-live="polite" style={{ "--say": "8em" } as React.CSSProperties}>
        {r.kind === "no line" ? (
          <>
            <p className="big">0 = 0 is not the equation of a line.</p>
            <p>Every point satisfies it. At least one of the three numbers must be different from 0.</p>
          </>
        ) : r.kind === "same" ? (
          <>
            <p className="big">Both equations give the same line.</p>
            <p>The three numbers of one are a multiple of those of the other. So all points of the line are common.</p>
          </>
        ) : (
          <>
            <p className="big">The common point is {names(low(r.at))}.</p>
            <p>
              {r.kind === "ground" ? (
                <>
                  Its height is not 0, so it is a point of the ground, with x = <Rat v={q(r.at[1], r.at[0])} /> and y = <Rat v={q(r.at[2], r.at[0])} />.
                </>
              ) : infinite.some(Boolean) ? (
                "One of your equations says h = 0. This is the line of all points at infinity, and on the glass it is the horizon. The common point is the direction of the other line."
              ) : (
                "Its height is 0. So it is no point of the ground, but the common direction of the two lines."
              )}{" "}
              {!seen
                ? "The line from the eye to it is parallel to the glass and does not reach it."
                : seen[1] > 0
                  ? "It lies behind you. If one continues the line through the eye, it meets the glass above the horizon."
                  : Math.abs(seen[0]) > 3 || seen[1] < -4
                    ? "On the glass it is outside the drawing."
                    : r.kind === "ground"
                      ? "It lies in front of you, and on the glass it is below the horizon."
                      : "On the glass it is a point of the horizon like any other."}
            </p>
          </>
        )}
      </div>
    </>
  );
}
