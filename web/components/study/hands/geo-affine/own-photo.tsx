"use client";

import { Choose, kept } from "../kit";
import { NONE, apply, cross, q, sub, through, type Pt, type Q } from "./exact";
import { Dot, Line, Name, Path, Plane, Point, Pull, Rat, nums, type View } from "./plane";

const own = kept<{ a: Pt; b: Pt; c: Pt; p: Pt }>({ a: [2, 2], b: [9, 3], c: [4, 7], p: [4, 1] });
const GIVEN: { name: string; a: Pt; b: Pt; c: Pt }[] = [
  { name: "from above", a: [2, 2], b: [9, 3], c: [4, 7] },
  { name: "in a mirror", a: [9, 2], b: [3, 3], c: [8, 8] },
  { name: "along the floor", a: [2, 3], b: [8, 6], c: [4, 4] },
];
const HALL: View = { x0: -1.5, y0: -2.5, w: 10, h: 9.5, u: 44 };
const PHOTO: View = { x0: 0, y0: 0, w: 12, h: 11.4, u: 440 / 12 };
const PLAN: Pt[] = [[0, 0], [6, 0], [0, 4]];
/** A sum of the letters with weights, those with the weight 0 left out. */
export function Mix({ w, names }: { w: Q[]; names: string[] }) {
  const parts = w.map((x, i) => ({ x, n: names[i] })).filter((p) => p.x.n !== 0n);
  return (
    <span style={{ whiteSpace: "nowrap" }}>
      {parts.map(({ x, n }, i) => (
        <span key={n}>
          {i ? (x.n < 0n ? " − " : " + ") : x.n < 0n ? "−" : ""}
          {!(x.d === 1n && (x.n === 1n || x.n === -1n)) && <Rat v={i && x.n < 0n ? sub(NONE, x) : x.n < 0n ? sub(NONE, x) : x} />} <i>{n}</i>
        </span>
      ))}
    </span>
  );
}

/** A hall and its photograph: the reader pulls the three corners in the photograph and a coin on the plan. The weights are the same on both sides. */
export default function OwnPhoto() {
  const { a, b, c, p } = own.use();
  const f = through(a, b, c, 6, 4);
  const image = apply(f, q(p[0] * 2, 2), q(p[1] * 2, 2));
  const w = [q(24 - 4 * p[0] - 6 * p[1], 24), q(p[0] * 2, 12), q(p[1] * 2, 8)];
  const turn = cross(a, b, c);
  const last = nums(apply(f, q(6), q(4)));
  const point = !turn && String(a) === String(b) && String(b) === String(c);
  return (
    <>
      <p>Left is the plan, right the photograph. Pull the coin on the plan, and pull the three corners in the photograph.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String([g.a, g.b, g.c]) === String([a, b, c]))} on={(i) => own.set({ a: GIVEN[i].a, b: GIVEN[i].b, c: GIVEN[i].c })} label="A photograph to begin with" />
      <div className="geo-pair">
        <Plane view={HALL} label="The plan of the hall, with the coin" over={(svg) => <Pull svg={svg} view={HALL} p={p} step={0.5} kind="b" label="The coin" on={(p) => own.set({ p })} />}>
          <Path view={HALL} p={[PLAN[0], PLAN[1], [6, 4], PLAN[2]]} fill />
          {PLAN.map((x, i) => (
            <g key={i}>
              <Dot view={HALL} p={x} />
              <Name view={HALL} p={x} dx={-17} dy={[24, 24, -10][i]}>
                {"ABC"[i]}
              </Name>
            </g>
          ))}
        </Plane>
        <Plane
          view={PHOTO}
          label="The photograph, with the images of the corners and of the coin"
          over={(svg) => (
            <>
              <Pull svg={svg} view={PHOTO} p={a} label="The corner A′" on={(a) => own.set({ a })} />
              <Pull svg={svg} view={PHOTO} p={b} label="The corner B′" on={(b) => own.set({ b })} />
              <Pull svg={svg} view={PHOTO} p={c} label="The corner C′" on={(c) => own.set({ c })} />
            </>
          )}
        >
          <Path view={PHOTO} p={[a, b, last, c]} fill />
          {!turn && !point && <Line view={PHOTO} is="pale" a={a} b={String(a) === String(b) ? c : b} />}
          <circle cx={(nums(image)[0] - PHOTO.x0) * PHOTO.u} cy={(PHOTO.y0 + PHOTO.h - nums(image)[1]) * PHOTO.u} r={8} className="dot-b" />
          {[a, b, c].map((x, i) => (
            <Name key={i} view={PHOTO} p={x} dx={-18} dy={-13}>
              {"ABC"[i]}′
            </Name>
          ))}
        </Plane>
      </div>
      <div className="duo__say geo-below" aria-live="polite" style={{ "--say": "9.5em" } as React.CSSProperties}>
        <p className="big">
          The coin is <Mix w={w} names={["A", "B", "C"]} />.
        </p>
        <p>
          So its picture is <Mix w={w} names={["A′", "B′", "C′"]} />, at <Point x={<Rat v={image[0]} />} y={<Rat v={image[1]} />} />. {w.some((x) => x.n < 0n) ? "A weight is negative, because the coin is not inside the triangle ABC. This changes nothing in the calculation." : "Now pull a corner of the photograph. The three weights stay."}
        </p>
        <p>
          {turn > 0
            ? "The three corners are not on one line, so one can read the weights off in the photograph too, and go back."
            : turn < 0
              ? "The corners go round the other way, as in a mirror. No camera above the floor makes such a picture. For the averages it makes no difference."
              : point
                ? "The whole floor has become one point. The coin has a picture, but from the picture nobody can find the coin."
                : "The three corners are on one line. The coin has a picture, but many places of the floor have the same one, and nobody can go back."}
        </p>
      </div>
    </>
  );
}
