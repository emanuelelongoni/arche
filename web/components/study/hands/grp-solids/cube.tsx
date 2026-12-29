"use client";

import { useState } from "react";
import { Choose } from "../kit";
import { act, mul, view, type Quat, type Vec } from "../grp-centres/space";
import { AXES, CUBE_TURNS, DIAGONALS, moved, whole } from "./solids";
import "./solids.css";

const at = (v: Vec) => {
  const [x, y] = view(v, 28, 0.45);
  return [150 + 82 * x, 150 - 82 * y];
};
const xy = (p: number[]) => p.map((v) => v.toFixed(1)).join(" ");
const FACES = AXES.flatMap((n, i) =>
  [1, -1].map((s) => {
    const [u, v] = [AXES[(i + 1) % 3], AXES[(i + 2) % 3]];
    return { n: n.map((x) => s * x) as Vec, i, round: ([[1, 1], [1, -1], [-1, -1], [-1, 1]] as const).map(([p, q]) => n.map((x, k) => s * x + p * u[k] + q * v[k]) as Vec) };
  }),
);
const ENDS = DIAGONALS.flatMap((v, i) => [v, v.map((x) => -x) as Vec].map((p) => ({ p, i })));

/** A cube that somebody turns. Watch the paint on its faces, or the four long diagonals. */
export default function Cube() {
  const [mode, watch] = useState(0);
  const [q, put] = useState<Quat>([1, 0, 0, 0]);
  const [n, count] = useState(0);
  const faces = whole(moved(q, AXES, true));
  const long = whole(moved(q, DIAGONALS, true));
  return (
    <>
      <Choose names={["Watch the painted faces", "Watch the four diagonals"]} at={mode} on={watch} label="What to watch" />
      <div className="duo">
        <svg viewBox="0 0 300 300" className="art art--square solid" role="img" aria-label={mode ? "A cube with numbers at the ends of its long diagonals" : "A cube with three kinds of faces"}>
          {FACES.map(({ n: m, i, round }, k) => ({ i, k, up: view(act(q, m), 28, 0.45)[2], d: round.map((v) => at(act(q, v))) }))
            .filter((f) => f.up > 0)
            .map((f) => (
              <path key={f.k} className={mode ? "pane" : `pane paint-${f.i}`} d={`M${f.d.map(xy).join("L")}Z`} />
            ))}
          {mode === 1 &&
            DIAGONALS.map((v, i) => <path key={i} className="axis" d={`M${xy(at(act(q, v)))}L${xy(at(act(q, v.map((x) => -x) as Vec)))}`} />)}
          {mode === 1 &&
            ENDS.map(({ p, i }, k) => {
              const [x, y] = at(act(q, p));
              return (
                <g key={k}>
                  <circle cx={x.toFixed(1)} cy={y.toFixed(1)} r={13} />
                  <text x={x.toFixed(1)} y={(y + 6).toFixed(1)}>
                    {i + 1}
                  </text>
                </g>
              );
            })}
        </svg>
        <div>
          <div className="choose choose--tall" role="group" aria-label="Turn the cube">
            {CUBE_TURNS.map((t) => (
              <button key={t.name} type="button" onClick={() => (put(mul(t.q, q)), count(n + 1))}>
                {t.name}
              </button>
            ))}
            <button type="button" onClick={() => (put([1, 0, 0, 0]), count(0))}>
              Back to the start
            </button>
          </div>
          <div className="duo__say" aria-live="polite" style={{ "--say": "7em" } as React.CSSProperties}>
            {n === 0 ? (
              <p>Turn the cube. You may do several turns one after another.</p>
            ) : mode ? (
              <p>{long === "e" ? "All four diagonals are in their old places, and so is every corner." : `The diagonals have moved: ${long}. Only one turn of the cube does this.`}</p>
            ) : (
              <p>
                {faces === "e" ? "Every colour is where it was." : "The colours have changed places."} {faces === "e" ? (long === "e" ? "And the cube is where it was." : "But the cube has been turned.") : "Four turns of the cube give this picture."}
              </p>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
