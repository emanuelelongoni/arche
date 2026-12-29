"use client";

import { useRef, type CSSProperties } from "react";
import { clamp } from "../numbers";
import { Choose, Frac, Grip, kept, signed } from "../kit";
import { SYSTEMS, reached, rows, solve, type Vec } from "./lattices";
import { Points, pair, plane } from "./parts";

const N = 5;
const P = plane(N, 44);
const LETTERS = "xyz";
const own = kept({ at: 0, p: 1, q: 1 });

/** A row of numbers before x, y, z. */
function Left({ by }: { by: number[] }) {
  const terms = by.map((v, i) => [v, LETTERS[i]] as const).filter(([v]) => v);
  if (!terms.length) return <>0</>;
  return (
    <>
      {terms.map(([v, l], i) => (
        <span key={l}>
          {i ? (v < 0 ? " − " : " + ") : v < 0 ? "−" : ""}
          {Math.abs(v) !== 1 && Math.abs(v)}
          <i>{l}</i>
        </span>
      ))}
    </>
  );
}

/** The right sides that whole numbers reach, and for each point a solution or a certificate, or (`moduli`) the numbers modulo which there is a solution. */
export default function Reach({ show = "proof" }: { show?: "proof" | "moduli" }) {
  const { at, p, q } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const system = SYSTEMS[at];
  const all = rows(system.columns);
  const b: Vec = [p, q];
  const { x, proof, modulo, last } = solve(system, b);
  const put = (v: Vec) => own.set({ p: clamp(v[0], -N, N), q: clamp(v[1], -N, N) });
  const [gx, gy] = P.at(b);
  const no = Array.from({ length: 11 }, (_, i) => i + 2).filter((n) => !modulo(n));
  return (
    <>
      <p>{show === "moduli" ? "The system and the right side are those that you chose before. You can change both here." : "Drag the ringed point. It is the right side (p, q). The large dots can be reached with whole numbers."}</p>
      <Choose names={["the matrix from above", ...SYSTEMS.slice(1).map((s) => s.name)]} at={at} on={(i) => own.set({ at: i })} label="The system" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${P.full} ${P.full}`} className="art art--square" role="group" aria-label="Right sides, and those that whole numbers reach">
          <Points n={N} p={P} on={(v) => reached(all, v)} />
          <circle className="mg-ring" cx={gx} cy={gy} r={17} />
          <Grip svg={svg} x={gx} y={gy} now={p} min={-N} max={N} says={`${pair(b)}, ${x ? "reached" : "not reached"}`} kind={x ? "a" : "b"} label="The right side" move={(u, v) => put(P.from(u, v))} nudge={(d, up) => put(up ? [p, q + d] : [p + d, q])} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "15em" } as CSSProperties}>
          {system.columns.length > 0 &&
            [0, 1].map((i) => (
              <p key={i} className="mg-eq">
                <span>
                  <Left by={system.columns.map((c) => c[i])} /> = {signed(b[i])}
                </span>
              </p>
            ))}
          {show === "moduli" ? (
            <>
              <p className="lab">Modulo which numbers is there a solution?</p>
              <p className="mg-list">
                {Array.from({ length: 11 }, (_, i) => i + 2).map((n) => (
                  <span key={n} data-no={!modulo(n) || undefined}>
                    {n}
                    <span className="sr">{modulo(n) ? ": yes" : ": no"}</span>
                  </span>
                ))}
              </p>
              <p>
                {x
                  ? `There is a whole solution, so there is one modulo every number. The last entry of the diagonal form is ${last}.`
                  : `There is none modulo ${no.join(", ").replace(/, (\d+)$/, " and $1")}. The last entry of the diagonal form is ${last}, and this number had to be among them.`}
              </p>
            </>
          ) : x ? (
            <>
              <p className="big">A whole solution</p>
              <p>
                {x.map((v, i) => (
                  <span key={i}>
                    {i > 0 && ", "}
                    <i>{LETTERS[i]}</i> = {signed(v)}
                  </span>
                ))}
              </p>
            </>
          ) : (
            <>
              <p className="big">A certificate</p>
              <p>
                Take <Frac n={proof!.row[0]} d={proof!.over} /> of the first equation and <Frac n={proof!.row[1]} d={proof!.over} /> of the second, and add. This gives
              </p>
              <p className="mg-eq">
                <span>
                  <Left by={proof!.left} /> = <Frac n={proof!.right} d={proof!.over} />
                </span>
              </p>
              <p>With whole numbers the left side is whole. The right side is not.</p>
            </>
          )}
        </div>
      </div>
    </>
  );
}
