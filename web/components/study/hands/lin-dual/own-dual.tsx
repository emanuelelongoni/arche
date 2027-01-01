"use client";

import { useRef, useState } from "react";
import { Choose } from "../kit";
import { q } from "../lin-shared/exact";
import { Combination } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip, to, type P2 } from "../lin-shared/sheet";
import "./dual.css";

const GIVEN: { name: string; b: [P2, P2] }[] = [
  { name: "t = 0", b: [[1, 0], [0, 1]] },
  { name: "t = 1", b: [[1, 0], [1, 1]] },
  { name: "b₁ doubled", b: [[2, 0], [0, 1]] },
  { name: "on one line", b: [[1, 1], [2, 2]] },
];
const S = 58;
const B = ({ i, star }: { i: number; star?: boolean }) => (
  <i>
    b<sub>{i + 1}</sub>
    {star && "*"}
  </i>
);

/** A basis of the plane, and the lines on which one of its two dual vectors has the values …, 0, 1, 2, … */
export default function OwnDual() {
  const svg = useRef<SVGSVGElement>(null);
  const [b, set] = useState(GIVEN[1].b);
  const [k, look] = useState(0);
  const [mine, other] = [b[k], b[1 - k]];
  const det = mine[0] * other[1] - mine[1] * other[0];
  // b* is (other₂·x − other₁·y) / det.
  const far = 12 / (Math.hypot(...other) || 1);
  const line = (n: number) => `M${to([mine[0] * n - other[0] * far, mine[1] * n - other[1] * far], S)}L${to([mine[0] * n + other[0] * far, mine[1] * n + other[1] * far], S)}`;
  return (
    <>
      <p>Pull the tips of the two basis vectors. Or begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.b.join(";") === b.join(";"))} on={(i) => set(GIVEN[i].b)} label="A basis to begin with" />{" "}
      <Choose names={["lines of b₁*", "lines of b₂*"]} at={k} on={look} label="Which dual vector is drawn" />
      <div className="duo">
        <Sheet svg={svg} s={S} label={`The vectors (${b[0].join(", ")}) and (${b[1].join(", ")})`}>
          {det !== 0 && (
            <svg x={0} y={0} width={480} height={420} viewBox="0 0 480 420" overflow="hidden">
              {[-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6].map((n) => (
                <path key={n} d={line(n)} className={`level ${n ? "" : "level--0"}`} />
              ))}
            </svg>
          )}
          {b.map((v, i) => (
            <g key={i}>
              <Arrow v={v} s={S} kind={i ? "b" : "a"} />
              <Name v={v} s={S}>
                b{"₁₂"[i]}
              </Name>
            </g>
          ))}
          {b.map((v, i) => (
            <Tip key={i} svg={svg} v={v} s={S} kind={i ? "b" : "a"} most={3} name={`The basis vector b${i + 1}`} on={(p) => set(b.map((o, j) => (j === i ? p : o)) as [P2, P2])} />
          ))}
        </Sheet>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          {det ? (
            <>
              <p className="big">
                <B i={k} star />(<i>x</i>, <i>y</i>) = <Combination of={[{ c: q(other[1], det), v: <i>x</i> }, { c: q(-other[0], det), v: <i>y</i> }]} />
              </p>
              <p>
                The thick line is where it is 0: the multiples of <B i={1 - k} />. At the tip of <B i={k} /> it is 1.
              </p>
              <p>
                Pull <B i={1 - k} />: the lines turn, although <B i={k} /> stays. Pull <B i={k} />: the lines keep their direction, and only their distance changes.
              </p>
            </>
          ) : (
            <>
              <p className="big">This is no basis.</p>
              <p>
                The two vectors lie on one line. Then vectors have no coordinates, and there is no <B i={k} star />, whatever <B i={k} /> is.
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
