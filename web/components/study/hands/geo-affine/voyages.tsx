"use client";

import { Choose, Scrub, kept } from "../kit";
import { num, type Pt } from "./exact";
import { voyages } from "./flats";
import { Arrow, Dot, Line, Plane, Point, Pull, Rat, nums, type View } from "./plane";

type Two = { p: Pt; v: Pt; r: Pt; w: Pt };
const own = kept<Two & { t: number }>({ p: [-4, -3], v: [2, 1], r: [4, -4], w: [-1, 2], t: 0 });
const GIVEN: (Two & { name: string })[] = [
  { name: "tracks that cross", p: [-4, -3], v: [2, 1], r: [4, -4], w: [-1, 2] },
  { name: "side by side", p: [-5, 2], v: [2, -1], r: [-3, -1], w: [2, -1] },
  { name: "one at anchor", p: [-5, -4], v: [2, 1], r: [1, -1], w: [0, 0] },
];
const VIEW: View = { x0: -7, y0: -6, w: 14, h: 12, u: 33 };
const plus = (p: Pt, v: Pt, t = 1): Pt => [p[0] + t * v[0], p[1] + t * v[1]];
const minus = (a: Pt, b: Pt): Pt => [a[0] - b[0], a[1] - b[1]];
const Hours = ({ v }: { v: { n: bigint; d: bigint } }) => {
  const n = v.n < 0n ? -v.n : v.n;
  return (
    <>
      <Rat v={{ n, d: v.d }} /> {n === v.d ? "hour" : "hours"}
    </>
  );
};

/** Two ships with starts and velocities of the reader's own: whether their lines in space have a common point, and how they pass each other if not. */
export default function Voyages() {
  const { p, v, r, w, t } = own.use();
  const s = voyages(p, v, r, w);
  const [one, two] = [plus(p, v, t), plus(r, w, t)];
  const past = (x: { n: bigint }) => x.n < 0n;
  return (
    <>
      <p>
        Two ships at noon. Pull the ships, and pull the tips of their arrows: an arrow is the way of one hour. Now it is <Scrub value={t} min={-6} max={12} px={16} label="Hours after noon" on={(t) => own.set({ t })} /> {t === 1 ? "hour" : "hours"} after noon.
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String([g.p, g.v, g.r, g.w]) === String([p, v, r, w]))} on={(i) => own.set({ p: GIVEN[i].p, v: GIVEN[i].v, r: GIVEN[i].r, w: GIVEN[i].w, t: 0 })} label="Two voyages to begin with" />
      <div className="duo">
        <Plane
          view={VIEW}
          label="The chart with the tracks of two ships"
          over={(svg) => (
            <>
              <Pull svg={svg} view={VIEW} p={plus(p, v)} label="The tip of the first arrow" on={(x) => own.set({ v: minus(x, p) })} />
              <Pull svg={svg} view={VIEW} p={plus(r, w)} kind="b" label="The tip of the second arrow" on={(x) => own.set({ w: minus(x, r) })} />
              <Pull svg={svg} view={VIEW} p={p} edge={2.4} label="The first ship at noon" on={(p) => own.set({ p })} />
              <Pull svg={svg} view={VIEW} p={r} edge={2.4} kind="b" label="The second ship at noon" on={(r) => own.set({ r })} />
            </>
          )}
        >
          <Line view={VIEW} a={p} b={plus(p, v)} is="pale" />
          <Line view={VIEW} a={r} b={plus(r, w)} is="pale" />
          <Arrow view={VIEW} a={p} b={plus(p, v)} />
          <Arrow view={VIEW} a={r} b={plus(r, w)} is="other" />
          {s.does === "skew" && s.tracks === "cross" && <Dot view={VIEW} p={nums(s.at)} open r={9} />}
          <Dot view={VIEW} p={one} r={5} />
          <Dot view={VIEW} p={two} r={5} />
        </Plane>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as React.CSSProperties}>
          {s.does === "together" ? (
            <>
              <p className="big">They are together all the time.</p>
              <p>In space, with the time as height, both voyages are one and the same line.</p>
            </>
          ) : s.does === "abreast" ? (
            <>
              <p className="big">They keep their distance for ever.</p>
              <p>In space the two voyages are parallel lines. The first ship always sees the other in the same direction, and always as far away.</p>
            </>
          ) : s.does === "meet" ? (
            <>
              <p className="big">{past(s.time) ? "They have met." : num(s.time) ? "They will collide." : "They are at one place at noon."}</p>
              <p>
                {num(s.time) !== 0 && (
                  <>
                    This {past(s.time) ? "was" : "is"} <Hours v={s.time} /> {past(s.time) ? "before" : "after"} noon.{" "}
                  </>
                )}
                In space the two lines have a common point. The shift between the ships at noon is a multiple of the difference of their velocities.
              </p>
            </>
          ) : s.tracks === "parallel" ? (
            <>
              <p className="big">They never meet, and the lines are skew.</p>
              <p>On the chart their tracks {String(v) === "0,0" || String(w) === "0,0" ? "have no common point, since one ship does not move and the other sails past" : "are parallel"}. But the ships do not sail equally, so in space the two lines have different directions.</p>
            </>
          ) : (
            <>
              <p className="big">They miss each other, and the lines are skew.</p>
              <p>
                The tracks cross at <Point x={<Rat v={s.at[0]} />} y={<Rat v={s.at[1]} />} />. The first ship is there <Hours v={s.first} /> {past(s.first) ? "before" : "after"} noon, and the second <Hours v={s.second} /> {past(s.second) ? "before" : "after"} noon.
              </p>
              <p>In space one line passes the other there, higher by the difference of these times. Can you make them collide?</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
