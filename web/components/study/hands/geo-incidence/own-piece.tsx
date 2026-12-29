"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { closest, lines, type P } from "./small";
import "../geo-helly/helly.css";
import "./incidence.css";

const N = 5;
const ALL: P[] = Array.from({ length: N * N }, (_, i) => [i % N, N - 1 - Math.floor(i / N)] as const);
const pick = (f: (p: P) => boolean) => ALL.map(f);
const GIVEN = [
  { name: "a square", on: pick(([x, y]) => x > 0 && x < 4 && y > 0 && y < 4) },
  { name: "a cross", on: pick(([x, y]) => x === 2 || y === 2) },
  { name: "all", on: pick(() => true) },
  { name: "nothing", on: pick(() => false) },
];
const S = 50;
const at = (p: P) => [S * (p[0] + 0.5), S * (N - 0.5 - p[1])] as const;

/** A piece of squared paper. The reader takes crossings, and the line of Kelly's proof has exactly two of them. */
export default function OwnPiece() {
  const [on, set] = useState(GIVEN[0].on);
  const p = ALL.filter((_, i) => on[i]);
  const all = lines(p);
  const best = closest(p);
  const two = all.filter((l) => l.length === 2).length;
  const [a, b] = best ? best.line.map((i) => p[i]) : [];
  const far = (k: number) => at([a[0] + k * (b[0] - a[0]), a[1] + k * (b[1] - a[1])]);
  return (
    <>
      <p>Take crossings, or put them back.</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => String(g.on) === String(on))} on={(i) => set(GIVEN[i].on)} label="Crossings to begin with" />
      <div className="duo duo--even">
        <div className="piece" role="group" aria-label="The crossings">
          <svg className="art" viewBox={`0 0 ${N * S} ${N * S}`} aria-hidden="true">
            {best && <path className="rim rim--warm" d={`M${far(-6)}L${far(6)}`} />}
            {best && <circle className="rim" cx={at(p[best.point])[0]} cy={at(p[best.point])[1]} r={14} />}
          </svg>
          {ALL.map((q, i) => (
            <button key={i} type="button" aria-pressed={on[i]} aria-label={`Column ${q[0] + 1}, row ${q[1] + 1}`} onClick={() => set(on.map((x, k) => (k === i ? !x : x)))} />
          ))}
        </div>
        <div className="duo__say" aria-live="polite" style={{ "--say": "14em" } as CSSProperties}>
          <p className="big">{best ? "This line has exactly two." : p.length < 3 ? "Take at least three." : "They all lie on one line."}</p>
          {best && (
            <>
              <p>
                Your {p.length} crossings have {all.length} lines, and {two} of them {two === 1 ? "has" : "have"} exactly two.
              </p>
              <p>The amber line and the ringed crossing are as close to each other as a line and a crossing beside it can be here.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
