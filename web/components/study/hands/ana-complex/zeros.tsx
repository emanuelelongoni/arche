"use client";

import { Choose, kept, Scrub } from "../kit";
import { dec } from "../numbers";
import { above, around, least, moved, size, type Point } from "./loops";
import { at, complex, CX, CY, Hold, ONE, Plane, Said, through } from "./plane";

const FIRST: Point[] = [[0.7, 0.6], [-0.9, 0.3], [0.2, -0.9], [1.9, 0.9]];
const own = kept({ all: FIRST, k: 4, R: 1.4, c: [0.9, -0.7] as Point });
const WIDEST = 3;
const count = (n: number) => (n === 1 ? "one zero" : `${n || "no"} zeros`);

/** The reader's own zeros and a disc: the values go round 0 as often as there are zeros inside. With `leash`, a constant is added. */
export default function Zeros({ show = "count" }: { show?: "count" | "leash" }) {
  const { all, k, R, c } = own.use();
  const zeros = all.slice(0, k);
  const edge = zeros.some((a) => Math.abs(size(a) - R) < 1e-6);
  const inside = (l: Point[]) => l.filter((a) => size(a) < R).length;
  const leash = show === "leash";
  const values = around(zeros, R);
  const dog = leash ? around(zeros, R, c) : [];
  // Directions are true. Distances are drawn as their k-th root, so that everything finds room.
  const most = Math.max(...values.map(size), ...dog.map(size)) ** (1 / k);
  const short = (w: Point): Point => {
    const r = size(w);
    const s = r ? (2.75 * r ** (1 / k)) / most / r : 0;
    return [w[0] * s, w[1] * s];
  };
  const min = least(zeros, R);
  const after = moved(zeros, c);
  const n = inside(zeros);
  const safe = leash && !edge ? above(zeros, R, size(c)) : null;
  // The moved zeros are computed with rounding, so nothing is said about one that is too near the edge.
  const near = after.some((a) => Math.abs(size(a) - R) < 5e-3);
  const m = inside(after);
  // Only a leash that is proved to be too long breaks the condition of the theorem.
  const unsure = safe === false ? "So the theorem promises nothing." : "It has not shown that the leash is short enough.";
  const exact = Math.abs(size(c) * 100 - Math.round(size(c) * 100)) < 1e-9;
  // A ring takes 8 units on each side of its centre.
  const fits = ([x, y]: Point) => Math.abs(x) * ONE <= CX - 8 && Math.abs(y) * ONE <= CY - 8;
  const away = after.filter((a) => !fits(a));
  // The dot of the post has the radius 6 in the drawing.
  const hidden = !edge && Math.min(...[...values, ...dog].map((w) => size(short(w)))) * ONE < 7;
  return (
    <>
      <p>{leash ? "Your zeros again. Now a constant c is added to the function: this is the dog, and c is the leash. Pull the ring to change it." : "Place the zeros of a polynomial f yourself, and make the disc larger or smaller. The point z goes once round the edge."}</p>
      {!leash && <Choose names={["1 zero", "2 zeros", "3 zeros", "4 zeros"]} at={k - 1} on={(i) => own.set({ k: i + 1 })} label="How many zeros" />}
      <div className="duo duo--even">
        <Plane label="The disc and the zeros">
          {(svg) => (
            <>
              <circle className="pl-fill" cx={CX} cy={CY} r={R * ONE} />
              <circle className="pl-way" cx={CX} cy={CY} r={R * ONE} />
              {leash && after.filter(fits).map((a, i) => <circle key={i} className="pl-ring" cx={+(CX + a[0] * ONE).toFixed(1)} cy={+(CY - a[1] * ONE).toFixed(1)} r={6} />)}
              {zeros.map((a, i) => (
                <Hold key={i} svg={svg} p={a} step={0.1} set={(p) => own.set({ all: all.map((o, j) => (j === i ? p : o)) })} label={`Zero ${i + 1}`} />
              ))}
              {leash && <Hold svg={svg} p={c} step={0.1} kind="b" set={(p) => own.set({ c: p })} label="The constant c" />}
              {leash && (
                <text className="pl-num" x={CX + c[0] * ONE + 20} y={CY - c[1] * ONE - 8}>
                  c
                </text>
              )}
            </>
          )}
        </Plane>
        <Plane label="The way of the values round 0" still>
          {() => (
            <>
              <path className="pl-way" d={`${through(values.map(short))}Z`} />
              {leash && <path className="pl-dog" d={`${through(dog.map(short))}Z`} />}
              <circle className="pl-post" cx={CX} cy={CY} r={6} />
              <circle className="pl-tip" cx={+at(short(values[0])).split(" ")[0]} cy={+at(short(values[0])).split(" ")[1]} r={5} />
            </>
          )}
        </Plane>
      </div>
      <Said tall="9em">
        <p>
          The disc has the radius <Scrub value={R} min={0.2} max={WIDEST} step={0.1} px={12} label="Radius of the disc" show={(v) => dec(v, 1)} on={(v) => own.set({ R: +v.toFixed(1) })} />.
        </p>
        {edge ? (
          <p className="big">A zero lies on the edge. Then f(z) runs through 0, and there is no number of turns.</p>
        ) : !leash ? (
          <>
            <p className="big">
              {count(n)[0].toUpperCase() + count(n).slice(1)} inside, and f(z) goes {n ? (n === 1 ? "once" : `${n} times`) : "0 times"} round 0.
            </p>
            <p>{n === 0 ? "The values may run round 0 for a while. But they turn back, and in the end no turn is left." : n === k ? "All zeros are inside. A larger disc changes nothing any more." : `For a zero a outside, the direction of z − a swings to and fro, and adds nothing in the end. ${zeros.some((a) => size(a) > R && size(a) < WIDEST) ? "Widen the disc until the edge passes over it." : "Pull it over the edge into the disc."}`}</p>
          </>
        ) : (
          <>
            <p className="big">
              |c| {exact ? "=" : "≈"} {dec(size(c), 2)}, and the smallest value of |f| at the edge is about {dec(min, 2)}. {safe ? `The leash is short enough: ${count(n)} before and after.` : safe === false ? "The leash is too long at some place." : "The two are too close for this calculation to decide."}
            </p>
            <p>
              {safe
                ? size(c) === 0 ? "The zeros are unchanged." : `None of the zeros has passed the edge.${away.length < k ? ` ${away.length ? "The small rings show new places, as far as they fit in the drawing." : "The small rings show their new places."}` : ""}`
                : near
                  ? `${unsure} A zero of f + c is so near the edge that this calculation does not decide on which side.`
                  : m === n
                    ? `${unsure} The computed count is still ${m}.`
                    : `${unsure} In fact the disc had ${count(n)}, and with c it has ${m}.`}
            </p>
          </>
        )}
        {leash && away.length > 0 && <p>Zeros of f + c whose rings do not fit in the drawing: {away.map((a) => complex(a, 2)).join(", ")}.</p>}
      </Said>
      <p className="lab">The second drawing shows f(z){leash ? " in green and f(z) + c in orange" : ""}. The directions seen from 0 are true, the distances are pressed together.{hidden && " Here a curve comes so close to 0 that the point hides on which side it passes."}</p>
    </>
  );
}
