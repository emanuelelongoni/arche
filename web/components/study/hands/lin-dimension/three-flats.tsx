"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { sizes, type V3 } from "./flats";
import "./dimension.css";

type State = { planes: boolean; v: V3[] };
const GIVEN: { name: string; at: State }[] = [
  { name: "three lines in a plane", at: { planes: false, v: [[1, 0, 0], [0, 1, 0], [1, 1, 0]] } },
  { name: "the three axes", at: { planes: false, v: [[1, 0, 0], [0, 1, 0], [0, 0, 1]] } },
  { name: "three planes through a line", at: { planes: true, v: [[1, 0, 0], [0, 1, 0], [1, 1, 0]] } },
  { name: "three walls", at: { planes: true, v: [[1, 0, 0], [0, 1, 0], [0, 0, 1]] } },
];
const NAMES = "UVW";
/** Seen from the front, a little from the right and from above. */
const see = ([x, y, z]: number[]) => [240 + 105 * (-0.62 * x + 0.92 * y), 205 + 105 * (0.36 * x + 0.24 * y - 0.95 * z)].map((v) => v.toFixed(1)).join(" ");
const long = (v: number[], l: number) => {
  const s = l / Math.hypot(...v);
  return v.map((x) => x * s);
};
const cross = (a: number[], b: number[]) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
/** A round piece of the plane with this normal vector. */
function disc(n: number[]) {
  const e = long(cross(n, Math.abs(n[0]) <= Math.abs(n[2]) ? [1, 0, 0] : [0, 0, 1]), 1.55);
  const f = long(cross(n, e), 1.55);
  return `M${Array.from({ length: 48 }, (_, i) => {
    const [c, s] = [Math.cos((i * Math.PI) / 24), Math.sin((i * Math.PI) / 24)];
    return see([0, 1, 2].map((k) => c * e[k] + s * f[k]));
  }).join("L")}Z`;
}

/** Three lines or three planes of the reader's own, and the rule that one would expect for their dimensions. */
export default function ThreeFlats() {
  const [{ planes, v }, set] = useState(GIVEN[0].at);
  const { one, two, three, sum, rule } = sizes(v, planes);
  const at = GIVEN.findIndex((g) => g.at.planes === planes && g.at.v.join(";") === v.join(";"));
  const zero = v.some((x) => !x.some(Boolean));
  return (
    <>
      <Choose names={GIVEN.map((g) => g.name)} at={at} on={(i) => set(GIVEN[i].at)} label="Three subspaces to begin with" />
      <div className="duo">
        <svg viewBox="0 0 480 410" className="art art--square flats" role="img" aria-label={planes ? "Three planes through the origin" : "Three lines through the origin"}>
          {[[1, 0, 0], [0, 1, 0], [0, 0, 1]].map((e) => (
            <path key={e.join()} d={`M${see(long(e, -1.9))}L${see(long(e, 1.9))}`} className="guide" />
          ))}
          {v.map((x, i) => x.some(Boolean) && (planes ? <path key={i} d={disc(x)} className={`flat flat-${i}`} /> : <path key={i} d={`M${see(long(x, -1.8))}L${see(long(x, 1.8))}`} className={`line3 line3-${i}`} />))}
          <circle cx={240} cy={205} r={5} className="dot-a" />
        </svg>
        <div>
          <p className="lab">{planes ? "Each plane consists of the (x, y, z) with" : "Each line consists of the multiples of"}</p>
          <div className="forms forms--key">
            {v.map((x, i) => (
              <p key={i} data-key={i}>
                <i>{NAMES[i]}</i>
                <span>
                  {!planes && "("}
                  {x.map((n, j) => (
                    <span key={j}>
                      {j > 0 && (planes ? " + " : ", ")}
                      <Scrub value={n} min={-3} max={3} px={20} label={`${NAMES[i]}, number ${j + 1}`} on={(to) => set({ planes, v: v.map((o, k) => (k === i ? (o.map((p, l) => (l === j ? to : p)) as V3) : o)) })} />
                      {planes && <i>&thinsp;{"xyz"[j]}</i>}
                    </span>
                  ))}
                  {planes ? " = 0" : ")"}
                </span>
              </p>
            ))}
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
            <p className="big">{sum === rule ? "This time the rule is right." : "The rule is wrong here."}</p>
            <p>
              It says {one.join(" + ")} − {two.join(" − ")} + {three} = {rule}. The sum has dimension {sum}.
            </p>
            <p>
              {zero
                ? planes
                  ? "With three zeros every (x, y, z) is a solution, and the plane has become the whole space."
                  : "With three zeros the line has become {0}."
                : sum === rule
                  ? sum === 3 && !two.includes(planes ? 2 : 1)
                    ? planes
                      ? "The three planes share only 0."
                      : "None of the three lines lies in the sum of the other two."
                    : `At least two of the ${planes ? "planes" : "lines"} are the same.`
                  : planes
                    ? "All three planes go through one line. The rule finds 4, in a space of dimension 3."
                    : "Each line lies in the plane of the other two, and shares only 0 with each of them."}
            </p>
          </div>
        </div>
      </div>
    </>
  );
}
