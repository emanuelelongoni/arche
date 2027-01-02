"use client";

import { useRef, useState } from "react";
import { Choose, signed } from "../kit";
import { q } from "../lin-shared/exact";
import { roots } from "../lin-shared/poly";
import { OwnTable, Ratio, Triple, and } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip, type P2, to } from "../lin-shared/sheet";
import { Polynomial } from "../lin-shared/written";
import { act, det, direction, nearby, scalar, trace } from "./plane";
import "./invariant.css";

const S = 34;
const GIVEN = [
  { name: "the matrix of the text", m: [[4, 1], [2, 3]] },
  { name: "a mirror", m: [[0, 1], [1, 0]] },
  { name: "a shear", m: [[1, 1], [0, 1]] },
  { name: "a quarter turn", m: [[0, 1], [-1, 0]] },
];

/** A matrix of the reader's own with its polynomial, and a vector with which they look for the lines that are kept. */
export default function OwnNumbers() {
  const svg = useRef<SVGSVGElement>(null);
  const [m, set] = useState(GIVEN[0].m);
  const [v, pull] = useState<P2>([1, 2]);
  const w = act(m, v);
  const [s, d] = [trace(m), det(m)];
  const { exact, text, near } = roots(s, d);
  const some = scalar(m);
  const zero = !v[0] && !v[1];
  const on = !zero && v[0] * w[1] === v[1] * w[0];
  const factor = on ? (v[0] ? q(w[0], v[0]) : q(w[1], v[1])) : null;
  return (
    <>
      <p>Pull at the entries, and at the vector. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.m.join(";") === m.join(";"))} on={(i) => set(GIVEN[i].m)} label="A matrix to begin with" />
      <div className="duo">
        <Sheet svg={svg} s={S} label="A vector v and its image Av">
          <svg x={0} y={0} width={480} height={420} viewBox="0 0 480 420" overflow="hidden">
            {!some &&
              near.map((l) => {
                const [x, y] = direction(m, l);
                const u = 12 / Math.hypot(x, y);
                return <path key={l} d={`M${to([-x * u, -y * u], S)}L${to([x * u, y * u], S)}`} className="kept-line" />;
              })}
            <Arrow v={w} s={S} kind="b" />
          </svg>
          <Arrow v={v} s={S} kind="a" />
          <Name v={v} s={S}>
            v
          </Name>
          <Tip svg={svg} v={v} s={S} kind="a" name="Your vector v" on={pull} />
        </Sheet>
        <div>
          <p>
            <OwnTable of={m} on={set} />
          </p>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            <p className="big">
              <Polynomial of={[q(d), q(-s), q(1)]} />
            </p>
            <p>
              {some
                ? `Every line is kept, with the factor ${signed(m[0][0])}.`
                : exact
                  ? exact.length === 2
                    ? <>The roots are {and(exact.map((r, i) => <Ratio key={i} v={r} />))}. There are two lines that are kept.</>
                    : <>There is only one root, <Ratio v={exact[0]} />, and only one line that is kept.</>
                  : text
                    ? <>The roots are {text}. There are two lines that are kept, but no whole point other than 0 lies on them.</>
                    : "It has no real root. No line is kept."}
            </p>
            <p>
              <i>v</i> = <Triple v={v} /> goes to <Triple v={w} />.{" "}
              {zero ? "But 0 is never called an eigenvector." : factor ? <>This is <Ratio v={factor} /> times <i>v</i>, so <i>v</i> is an eigenvector.</> : <>This is no multiple of <i>v</i>.{near.some((l) => nearby(m, l)) && !some && exact && " Pull v onto a line that is kept."}</>}
            </p>
          </div>
        </div>
      </div>
    </>
  );
}
