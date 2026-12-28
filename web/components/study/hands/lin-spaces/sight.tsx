"use client";

import { useState } from "react";
import { Choose, Scrub, signed } from "../kit";
import { Triple, and } from "../lin-shared/parts";
import { CORNERS, EDGES, groups, inner, plane, type V3 } from "./cube";
import { sight } from "./own";
import "./sight.css";

const WAYS: { name: string; w: V3 }[] = [
  { name: "along the diagonal", w: [1, 1, 1] },
  { name: "across one face", w: [1, 1, 0] },
  { name: "along an edge", w: [0, 1, 0] },
  { name: "a little askew", w: [2, 1, 1] },
];
const ASKED: { name: string; m: V3 }[] = [
  { name: "x − y", m: [1, -1, 0] },
  { name: "x + y + z", m: [1, 1, 1] },
  { name: "x + y − 2z", m: [1, 1, -2] },
];
const name = (i: number) => `(${CORNERS[i].join(", ")})`;
const Pair = ({ g }: { g: number[] }) => <>{and(g.map((i) => <Triple key={i} v={CORNERS[i]} />))}</>;
const triple = (v: V3) => `(${v.map(signed).join(", ")})`;

/** The cube of wire, seen in a direction of the reader's own: how many corners there are to see (`corners`), and which measurements make sense in the picture (`measure`). */
export default function Sight({ show = "corners" }: { show?: "corners" | "measure" }) {
  const { w } = sight.use();
  const [m, ask] = useState<V3>([1, -1, 0]);
  const none = !w.some(Boolean);
  // With nothing made zero, the cube is drawn from somewhere where no two corners hide each other.
  const [right, up] = plane(none ? [5, 3, 2] : w);
  const at = CORNERS.map((c) => {
    const d = c.map((x) => x - 0.5);
    return [240 + inner(d, right) * 188, 200 - inner(d, up) * 188].map((v) => Math.round(v * 10) / 10);
  });
  const seen = groups(w);
  const hidden = seen.filter((g) => g.length > 1);
  const values = CORNERS.map((c) => inner(m, c));
  const onW = inner(m, w);
  const fits = !onW;
  const clash = seen.find((g) => new Set(g.map((i) => values[i])).size > 1);
  const pull = (v: V3, i: number, label: string, on: (v: V3) => void) => <Scrub key={i} value={v[i]} min={-3} max={3} px={20} label={`${label}, number ${i + 1}`} on={(x) => on(v.map((y, k) => (k === i ? x : y)) as V3)} />;
  const three = (v: V3, label: string, on: (v: V3) => void) => (
    <>
      ({pull(v, 0, label, on)}, {pull(v, 1, label, on)}, {pull(v, 2, label, on)})
    </>
  );
  return (
    <>
      <p>
        {show === "corners" ? "Look at the cube in the direction" : "You look in the direction"} {three(w, "Direction of sight", (v) => sight.set({ w: v }))}.
        {show === "measure" && (
          <>
            {" "}
            Now measure {pull(m, 0, "Measurement", ask)} <i>x</i> + {pull(m, 1, "Measurement", ask)} <i>y</i> + {pull(m, 2, "Measurement", ask)} <i>z</i> at each corner.
          </>
        )}
      </p>
      <Choose names={WAYS.map((o) => o.name)} at={WAYS.findIndex((o) => o.w.join() === w.join())} on={(i) => sight.set({ w: WAYS[i].w })} label="A direction to begin with" />
      {show === "measure" && (
        <>
          {" "}
          <Choose names={ASKED.map((o) => o.name)} at={ASKED.findIndex((o) => o.m.join() === m.join())} on={(i) => ask(ASKED[i].m)} label="A measurement to begin with" />
        </>
      )}
      <div className="duo">
        <svg viewBox="0 0 480 400" className="art art--square wire" role="img" aria-label={`The cube in the direction ${triple(w)}: ${seen.length} corners to see`}>
          {EDGES.map(([i, j]) => (
            <path key={`${i}${j}`} d={`M${at[i]}L${at[j]}`} className="wire__edge" />
          ))}
          {seen.map((g) => {
            const [x, y] = at[g[0]];
            const said = [...new Set(g.map((i) => values[i]))];
            // The words stand away from the middle of the picture.
            const [dx, dy] = [x - 240, y - 200];
            const l = Math.hypot(dx, dy);
            const [tx, ty] = l < 8 ? [x + 22, y + 34] : [x + (dx / l) * 34, y + (dy / l) * 30 + 6];
            return (
              <g key={g[0]}>
                <circle cx={x} cy={y} r={g.length > 1 ? 11 : 7} className={show === "measure" && said.length > 1 ? "wire__clash" : "dot-a"} />
                {show === "measure" ? (
                  <text x={tx} y={ty} className="cap">
                    {said.map(signed).join(" or ")}
                  </text>
                ) : (
                  g.length > 1 && (
                    <text x={tx} y={ty} className="cap">
                      {g.length}
                    </text>
                  )
                )}
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "12em" } as React.CSSProperties}>
          {show === "corners" ? (
            none ? (
              <>
                <p className="big">Nothing is made zero.</p>
                <p>The subspace of the multiples of (0, 0, 0) contains only 0. All eight corners stay apart, and nothing is lost of space.</p>
              </>
            ) : (
              <>
                <p className="big">You see {seen.length === 8 ? "all eight" : seen.length} corners.</p>
                <p>
                  {hidden.length ? (
                    <>
                      One behind the other stand {and(hidden.map((g) => <Pair key={g[0]} g={g} />))}. {hidden.length === 1 ? "The difference of the two is" : "Each time the difference is"} a multiple of {triple(w)}.
                    </>
                  ) : (
                    `No difference of two corners is a multiple of ${triple(w)}, except 0. But other points of space do hide each other: (0, 0, 0) and ${triple(w)}, for example.`
                  )}
                </p>
              </>
            )
          ) : (
            <>
              <p className="big">{fits ? "This makes sense in the picture." : "This makes no sense in the picture."}</p>
              <p>
                {fits
                  ? none
                    ? "Nothing was made zero, so every measurement is left."
                    : `It gives 0 at ${triple(w)}. So points that look the same get the same number.`
                  : `At ${triple(w)} it gives ${signed(onW)}, and not 0. But ${triple(w)} looks like (0, 0, 0). ${clash ? `The corners ${clash.map(name).join(" and ")} have the same place and give ${[...new Set(clash.map((i) => values[i]))].map(signed).join(" and ")}.` : "Among the corners of the cube one does not notice it, for no two of them have the same place."}`}
              </p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
