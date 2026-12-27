"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { mod } from "../ring-quadratic/ring";
import { WIDTH } from "./line";
import { at, factors, primesTo, roots, type Poly } from "./numbers";
import "./line.css";

const CURVES: Poly[] = [
  { name: "X² + 1", c: [1, 0, 1] },
  { name: "X² − 6", c: [-6, 0, 1] },
  { name: "X² − 4", c: [-4, 0, 1] },
  { name: "X³ − 2", c: [-2, 0, 0, 1] },
  { name: "2X + 1", c: [1, 2] },
];
const PRIMES = primesTo(13);
const [H, LOW] = [420, 366];
const X = (i: number) => 60 + i * 92;
const Y = (r: number) => LOW - 14 - r * 25;
const minus = (v: number) => (v < 0 ? `−${-v}` : `${v}`);
const UP: Record<string, string> = { 1: "", 2: "²", 3: "³" };

/** A curve of the reader's choice, and the line X − a that they move: where they meet, and how closely. */
export default function OwnCurve() {
  const [which, choose] = useState(0);
  const [a, move] = useState(8);
  const { name, c } = CURVES[which];
  const v = at(c, a);
  const all = v ? factors(v) : [];
  const beyond = all.filter(([p]) => p > 13).map(([p]) => p);
  const line = PRIMES.map((p, i) => `${X(i)} ${Y(mod(a, p))}`).join("L");
  const deep = all.filter(([, e]) => e > 1);
  return (
    <>
      <p>
        The curve of {name} stands still. Move the curve of <i>X</i> − <i>a</i>, with <i>a</i> = <Scrub value={a} min={-60} max={200} px={9} label="The number a" on={move} />.
      </p>
      <Choose names={CURVES.map((f) => f.name)} at={which} on={choose} label="The curve that stands still" />
      <div className="duo">
        <svg viewBox={`0 0 ${WIDTH} ${H}`} className="art art--square" role="img" aria-label={v ? `The curves meet over ${all.map(([p]) => p).join(", ") || "no prime number"}` : "One curve lies in the other"}>
          {PRIMES.map((p, i) => (
            <g key={p}>
              <path className="rs-tie" d={`M${X(i)} ${Y(p - 1) - 12}V${LOW}`} opacity={0.5} />
              {Array.from({ length: p }, (_, r) => (
                <circle key={r} cx={X(i)} cy={Y(r)} r={3.5} className="rs-dust" />
              ))}
              <text x={X(i)} y={LOW + 34} className="rs-name">
                {p}
              </text>
            </g>
          ))}
          <path className="rs-curve rs-curve--b" d={`M${line}`} opacity={0.55} />
          {PRIMES.map((p, i) => {
            const on = roots(c, p);
            const r = mod(a, p);
            const e = all.find(([q]) => q === p)?.[1] ?? (v ? 0 : 1);
            return (
              <g key={p}>
                {on.map((x) => (
                  <circle key={x} cx={X(i)} cy={Y(x)} r={8} className="rs-on" />
                ))}
                <circle cx={X(i)} cy={Y(r)} r={8} className="rs-other" />
                {Array.from({ length: Math.min(e, 5) }, (_, k) => (
                  <circle key={k} cx={X(i)} cy={Y(r)} r={13 + 5 * k} className="rs-meet" />
                ))}
              </g>
            );
          })}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="lab">
            <i>f</i> = {name}
          </p>
          {!v ? (
            <>
              <p className="big">
                <i>f</i>({minus(a)}) = 0.
              </p>
              <p>So X {a < 0 ? "+" : "−"} {Math.abs(a)} divides {name}, and its whole curve lies in the other. There are infinitely many common points.</p>
            </>
          ) : (
            <>
              <p className="big">
                <i>f</i>({minus(a)}) = {minus(v)}
                {(all.length > 1 || deep.length > 0) && (
                  <>
                    {" "}
                    = {v < 0 && "−"}
                    {all.map(([p, e], i) => (
                      <span key={p}>
                        {i > 0 && " · "}
                        {p}
                        {e > 1 && (e < 4 ? UP[e] : <sup>{e}</sup>)}
                      </span>
                    ))}
                  </>
                )}
              </p>
              <p>
                {!all.length ? "No prime number divides it, so the two curves do not meet at all." : `They meet over ${all.map(([p]) => p).join(all.length === 2 ? " and " : ", ")}, and nowhere else.`}
                {deep.length > 0 && ` The factor ${deep[0][0]} occurs ${deep[0][1]} times: so closely they meet there.`}
                {beyond.length > 0 && ` ${beyond.length === 1 ? `The point over ${beyond[0]} lies` : "Some of these points lie"} to the right of the picture.`}
              </p>
            </>
          )}
          <p>{which === 4 ? "Over 2 the curve of 2X + 1 has no point." : `Points of ${name} that are no remainders are not drawn. The curve of X − a never goes through them.`}</p>
        </div>
      </div>
    </>
  );
}
