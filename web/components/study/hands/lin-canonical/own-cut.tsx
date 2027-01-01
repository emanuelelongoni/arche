"use client";

import { useRef } from "react";
import { Choose, kept } from "../kit";
import { Within, say } from "../lin-det/parts";
import { Whole } from "../lin-nearest/parts";
import { Vector } from "../lin-shared/parts";
import { QQ, q, solve } from "../lin-shared/exact";
import { Arrow, Name, Sheet, Tip, type P2 } from "../lin-shared/sheet";
import "./own-cut.css";

const GIVEN: { name: string; d: P2; e: P2; v: P2 }[] = [
  { name: "two lines", d: [2, 1], e: [-1, 1], v: [2, 4] },
  { name: "nearly one line", d: [2, 1], e: [3, 1], v: [1, 1] },
  { name: "one line", d: [2, 1], e: [4, 2], v: [1, 3] },
  { name: "v on a line", d: [2, 1], e: [-1, 1], v: [4, 2] },
];
const own = kept<{ d: P2; e: P2; v: P2 }>(GIVEN[0]);
const S = 40;

/** An operator with the eigenvalues 1 and 2 on two lines of the reader's own, and a vector that it takes apart. */
export default function OwnCut() {
  const svg = useRef<SVGSVGElement>(null);
  const { d, e, v } = own.use();
  const some = (x: P2) => x[0] !== 0 || x[1] !== 0;
  const cross = d[0] * e[1] - d[1] * e[0];
  const c = cross ? solve(QQ, [0, 1].map((i) => [q(d[i]), q(e[i])]), v.map((x) => q(x))).x! : null;
  const part = (k: 0 | 1) => [d, e][k].map((x) => QQ.mul(c![k], q(x)));
  const plane = (k: 0 | 1) => part(k).map(([n, m]) => n / m) as P2;
  const on = d[0] * v[1] === d[1] * v[0];
  return (
    <>
      <p>
        <i>T</i> leaves the vectors of the green line as they are, and doubles those of the dashed line. Turn the lines, and pull <i>v</i>. Or take
      </p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => [g.d, g.e, g.v].join() === [d, e, v].join())} on={(i) => own.set(GIVEN[i])} label="Two lines and a vector to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`Two lines through (${d.join(", ")}) and (${e.join(", ")}), and the vector (${v.join(", ")})`}>
          <Within>
            {some(e) && <Whole d={e} s={S} kind="perp-line" />}
            {some(d) && <Whole d={d} s={S} kind="own-line" />}
            {c && <path className="cut__sides" d={`M${[plane(0), v, plane(1)].map((p) => `${(240 + p[0] * S).toFixed(1)} ${(210 - p[1] * S).toFixed(1)}`).join("L")}`} />}
            {c && <Arrow v={plane(0)} s={S} kind="a" />}
            {c && <Arrow v={plane(1)} s={S} kind="b" />}
            <Arrow v={v} s={S} kind="c" />
          </Within>
          <Name v={v} s={S}>
            v
          </Name>
          <Tip svg={svg} v={e} s={S} kind="b" name="A point of the line that is doubled" on={(e) => own.set({ e })} />
          <Tip svg={svg} v={d} s={S} kind="a" name="A point of the line that is fixed" on={(d) => own.set({ d })} />
          <Tip svg={svg} v={v} s={S} kind="b" name="The vector v" on={(v) => own.set({ v })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as React.CSSProperties}>
          {c ? (
            <>
              <p>
                <i>x</i> = 2<i>v</i> − <i>Tv</i> = <Vector v={part(0)} /> and <i>y</i> = <i>Tv</i> − <i>v</i> = <Vector v={part(1)} />.
              </p>
              <p className="big">{say("*v* = *x* + *y*")}</p>
              <p>
                {some(v)
                  ? c[0][0] && c[1][0]
                    ? say("The equation 1 = (2 − *t*) + (*t* − 1) has found the parts. When the lines are close together, the parts can become long, as in “nearly one line”.")
                    : say("One of the parts is 0, because *v* lies on one of the lines.")
                  : say("Both parts are 0.")}
              </p>
            </>
          ) : (
            <>
              <p className="big">{some(d) && some(e) ? "The two lines have become one." : "One of the lines is missing."}</p>
              <p>
                {some(d) && some(e)
                  ? say(`One vector that is not 0 cannot be fixed and doubled, so there is no such *T*. And sums of vectors on one line stay on it. ${on ? "Here *v* lies on it." : "*v* does not lie on it, and cannot be cut."}`)
                  : "A line needs a vector that is not 0."}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
