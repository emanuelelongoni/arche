"use client";

import { useRef } from "react";
import { Choose, kept, signed } from "../kit";
import { dec } from "../numbers";
import { Slab, Within, say } from "../lin-det/parts";
import { Combination } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip, type P2 } from "../lin-shared/sheet";
import { Pair, Right, Whole } from "./parts";
import { USUAL, det, dot, num, split } from "./right";

const GIVEN: { name: string; v: P2; w: P2 }[] = [
  { name: "the example", v: [1, 3], w: [3, 1] },
  { name: "at a right angle", v: [-1, 2], w: [4, 2] },
  { name: "an obtuse angle", v: [-3, 2], w: [3, 1] },
  { name: "on one line", v: [-2, -1], w: [4, 2] },
];
const own = kept<{ v: P2; w: P2 }>({ v: GIVEN[0].v, w: GIVEN[0].w });
const S = 44;
const Root = ({ n }: { n: number }) => {
  const r = Math.sqrt(n);
  return Number.isInteger(r) ? <>{r}</> : <>√{n}</>;
};

/** Two vectors of the reader's own, one without its shadow on the other: the inequality with what it leaves out (`rest`), or a slanted box made straight (`box`). */
export default function OwnRest({ show = "rest" }: { show?: "rest" | "box" }) {
  const svg = useRef<SVGSVGElement>(null);
  const { v, w } = own.use();
  const got = split(USUAL, w, v);
  const r = got && (got.r.map(num) as P2);
  const box = show === "box";
  const [first, second] = box ? ["a₁", "a₂"] : ["w", "v"];
  const [p, d, vv, ww] = [dot(v, w), Math.abs(det(v, w)), dot(v, v), dot(w, w)];
  const all = vv * ww;
  return (
    <>
      <p>{say(box ? "Pull the two edges *a*₁ and *a*₂. Or take" : "Pull *v* and *w*. Or take")}</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => [g.v, g.w].join() === [v, w].join())} on={(i) => own.set({ v: GIVEN[i].v, w: GIVEN[i].w })} label="Vectors to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`${second} = (${v.join(", ")}), ${first} = (${w.join(", ")})`}>
          <Within>
            {got && <Whole d={w} s={S} />}
            {box && <Slab v={w} w={v} s={S} kind="c" />}
            {box && r && <Slab v={w} w={r} s={S} kind="a" />}
          </Within>
          {r &&
            (box ? (
              <Arrow v={r} s={S} kind="b" thin />
            ) : (
              <>
                <Arrow v={[v[0] - r[0], v[1] - r[1]]} s={S} kind="a" thin />
                <Arrow v={v} from={[v[0] - r[0], v[1] - r[1]]} s={S} kind="b" thin />
                <Right at={[v[0] - r[0], v[1] - r[1]]} d={[r[0] - v[0], r[1] - v[1]]} e={r} s={S} />
              </>
            ))}
          <Arrow v={w} s={S} kind="a" />
          <Arrow v={v} s={S} kind="c" />
          <Name v={w} s={S}>
            {first}
          </Name>
          <Name v={v} s={S}>
            {second}
          </Name>
          <Tip svg={svg} v={w} s={S} kind="a" name={`The vector ${first}`} on={(w) => own.set({ w })} />
          <Tip svg={svg} v={v} s={S} kind="b" name={`The vector ${second}`} on={(v) => own.set({ v })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {!got ? (
            <>
              <p className="big">{box ? "The first edge is 0, and there is no box." : say("With *w* = 0 both sides are 0.")}</p>
              <p>{box ? "Its volume is 0, and so is the product of the lengths." : "There is no part along 0, so this case needs its own line in the proof."}</p>
            </>
          ) : box ? (
            <>
              <p>
                {say("What is left of *a*₂ is *b*₂ = ")}
                <Pair v={got.r} />.
              </p>
              <p className="big">{d ? `Both boxes have the area ${d}.` : "The box is flat, and its area is 0."}</p>
              <p>
                The edges have the lengths <Root n={ww} /> and <Root n={vv} />. {d * d === all ? "Their product is the area, because the edges are perpendicular: nothing was taken away." : <>Their product is {Number.isInteger(Math.sqrt(all)) ? Math.sqrt(all) : `about ${dec(Math.sqrt(all))}`}. {say("The area is smaller, because *b*₂ is shorter than *a*₂.")}</>}
              </p>
            </>
          ) : (
            <>
              <p>
                <i>v</i> = <Combination of={[{ c: got.c, v: <i>w</i> }]} /> + <Pair v={got.r} />, and ⟨<i>v</i>, <i>w</i>⟩ = {signed(p)}.
              </p>
              <p className="big">{say(d ? `${Math.abs(p)} is less than ‖*v*‖ ‖*w*‖ = ${Number.isInteger(Math.sqrt(all)) ? Math.sqrt(all) : `√${all}`}.` : `${Math.abs(p)} = ‖*v*‖ ‖*w*‖. Nothing is left of *v*.`)}</p>
              <p>
                {say(
                  d
                    ? `In squares: ${p * p} + ${d * d} = ${all}. The ${d * d} is ‖*r*‖² ‖*w*‖², which was thrown away. Here in the plane it is the square of an area: the parallelogram of *v* and *w* has the area ${d}.`
                    : "The two vectors are dependent. This is the only case with equality.",
                )}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
