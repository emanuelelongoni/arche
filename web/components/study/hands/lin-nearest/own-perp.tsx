"use client";

import { useRef } from "react";
import { Choose, kept, signed } from "../kit";
import { Within, say } from "../lin-det/parts";
import { Combination, Triple } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip, type P2 } from "../lin-shared/sheet";
import { Beside, Pair, Whole } from "./parts";
import { by, det, num, perp, split, type Gram } from "./right";

const FORMS: { name: string; G: Gram; rule: string; what: string }[] = [
  { name: "the mirror", G: [[0, 1], [1, 0]], rule: "*x*₁*y*₂ + *x*₂*y*₁", what: "It is the mirror image in the first axis." },
  { name: "the usual one", G: [[1, 0], [0, 1]], rule: "*x*₁*y*₁ + *x*₂*y*₂", what: "It is the line turned by a right angle." },
  { name: "one minus", G: [[1, 0], [0, -1]], rule: "*x*₁*y*₁ − *x*₂*y*₂", what: "It is the mirror image in the line of (1, 1)." },
  { name: "the area", G: [[0, 1], [-1, 0]], rule: "*x*₁*y*₂ − *x*₂*y*₁", what: "" },
  { name: "half blind", G: [[1, 0], [0, 0]], rule: "*x*₁*y*₁", what: "It is the second axis, whatever *v* is." },
];
/** The reader's own form and vectors. */
const own = kept<{ f: number; v: P2; w: P2 }>({ f: 0, v: [3, 1], w: [1, 3] });
const S = 44;

/** A form of the reader's choice: the perpendicular line of a vector (`line`), or a second vector as a sum of two parts (`split`). */
export default function OwnPerp({ show = "line" }: { show?: "line" | "split" }) {
  const svg = useRef<SVGSVGElement>(null);
  const { f, v, w } = own.use();
  const { G, rule, what } = FORMS[f];
  const p = perp(G, v);
  const [zero, n] = [!v[0] && !v[1], by(G, v, v)];
  const parts = show === "split" ? split(G, v, w) : null;
  const on = det(v, w) === 0;
  const r = parts && (parts.r.map(num) as P2);
  return (
    <>
      <p>{show === "line" ? say("Choose a form, and pull *v*.") : say("*U* is the line of *v*. Pull *v* and *w*. Is *w* a sum of a vector of *U* and one that is perpendicular to *v*?")}</p>
      <Choose names={FORMS.map((x) => x.name)} at={f} on={(f) => own.set({ f })} label="The form" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`The vector v = (${v.join(", ")}) and the line perpendicular to it`}>
          <Within>
            {!zero && <Whole d={v} s={S} kind="own-line" />}
            {p && <Whole d={p} s={S} kind="perp-line" />}
            {parts && r && <Whole d={v} at={r} s={S} />}
          </Within>
          {parts && r && (
            <>
              <Arrow v={[w[0] - r[0], w[1] - r[1]]} s={S} kind="a" thin />
              <Arrow v={r} s={S} kind="b" thin />
            </>
          )}
          {show === "split" && (
            <>
              <Arrow v={w} s={S} kind="c" />
              <Name v={w} s={S}>
                w
              </Name>
            </>
          )}
          <Arrow v={v} s={S} kind="a" />
          <Beside v={v} s={S}>
            v
          </Beside>
          {show === "split" && <Tip svg={svg} v={w} s={S} kind="b" name="The vector w" on={(w) => own.set({ w })} />}
          <Tip svg={svg} v={v} s={S} kind="a" name="The vector v" on={(v) => own.set({ v })} />
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p>{say(`*b*(*x*, *y*) = ${rule}, and *b*(*v*, *v*) = ${signed(n)}.`)}</p>
          {zero ? (
            <p className="big">{say(show === "line" ? "*v* = 0 is perpendicular to everything." : "With *v* = 0 the space *U* is only the point 0, and everything is perpendicular to it.")}</p>
          ) : !p ? (
            <>
              <p className="big">{say("*v* is perpendicular to every vector.")}</p>
              <p>{say(show === "line" ? "For this form *v* is as good as 0. The form is degenerate." : "So *w* is a sum of this kind, but in many ways: *U* itself lies in the perpendicular space.")}</p>
            </>
          ) : show === "line" ? (
            <>
              <p className="big">
                {say("Perpendicular to *v* is the line of ")}
                <Triple v={p} />
                {n ? "." : say(". This is the line of *v* itself.")}
              </p>
              <p>{say(f === 3 ? "For this form every vector is perpendicular to itself, and so is every line." : `${what}${f === 1 ? " Only 0 is perpendicular to itself." : n ? (f === 4 ? "" : " Can you find a line that is perpendicular to itself?") : f === 4 ? "" : " Two lines are their own mirror images."}`)}</p>
            </>
          ) : parts ? (
            <>
              <p className="big">
                <i>w</i> = <Combination of={[{ c: parts.c, v: <i>v</i> }]} /> + <Pair v={parts.r} />
              </p>
              <p>{say("The first part lies in *U*, and the second one is perpendicular to *v*. This works for every *w*, because *b*(*v*, *v*) is not 0.")}</p>
            </>
          ) : (
            <>
              <p className="big">{say(on ? "This *w* lies in *U*. But most vectors do not." : "No. *w* is not such a sum.")}</p>
              <p>{say("The perpendicular line lies on top of *U*. Whatever one adds, one stays on this line. The dimensions are right, 1 + 1 = 2, and still the plane is not filled.")}</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
