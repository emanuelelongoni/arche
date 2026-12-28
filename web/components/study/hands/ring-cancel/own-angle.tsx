"use client";

import { useRef } from "react";
import { Choose, Grip, kept } from "../kit";
import { Say } from "../ring-shared/parts";
import { mod } from "./residues";

/** All angles here are multiples of a 144th of a turn, so that halves, thirds and quarters of t can be hit exactly. */
const TURN = 144;
const own = kept({ n: 2, one: 34, w: 50 });
const NAMES = { 2: "the half turn", 3: "a third of a turn", 4: "a quarter of a turn" };
/** The point w is pulled on a smaller circle, so that it never lies on the point 1. */
const [C, R, INNER] = [170, 118, 62];
const at = (a: number, r: number) => [C + r * Math.cos((2 * Math.PI * a) / TURN), C - r * Math.sin((2 * Math.PI * a) / TURN)].map((x) => Number(x.toFixed(2)));
const degrees = (a: number) => `${String(mod(a, TURN) * 2.5).replace(/\.0$/, "")}°`;

/** The reader looks for a value of the product t · u that satisfies both distributive laws, and there is none. */
export default function OwnAngle() {
  const { n, one, w } = own.use();
  const svg = useRef<SVGSVGElement>(null);
  const t = TURN / n;
  const sum = mod(n * w, TURN);
  const near = (x: number, y: number, step: number) => mod(Math.round((Math.atan2(C - y, x - C) / (2 * Math.PI) / step) * TURN) * step, TURN);
  const pullW = (x: number, y: number) => {
    const a = near(x, y, 1);
    const s = TURN / n / n;
    const hit = Math.round(a / s) * s;
    own.set({ w: mod(Math.abs(a - hit) <= 1 ? hit : a, TURN) });
  };
  const [tx, ty] = at(t, R);
  const [sx, sy] = at(sum, R);
  // The caption 1 moves outwards where it would lie on the caption 0 or t.
  const out = [0, t].some((a) => Math.min(mod(one - a, TURN), mod(a - one, TURN)) < 5) ? R + 42 : R + 26;
  const [ux, uy] = at(one / n, R - 22);
  const turn = (2 * Math.PI * one) / n / TURN;
  const word = ["", "", "two", "three", "four"][n];
  const ray = (a: number, kind: string, dash?: string) => <path className={kind} strokeDasharray={dash} d={`M${C} ${C}L${at(a, R).join(" ")}`} />;
  return (
    <>
      <p>
        Be the inventor of a product. Say which angle shall be the <b>1</b>, and what the product <i>w</i> = <i>t</i> · <i>u</i> shall be, where <i>u</i> is {n === 2 ? "half" : n === 3 ? "a third" : "a quarter"} of the 1 and <i>t</i> is
      </p>
      <Choose names={Object.values(NAMES)} at={n - 2} on={(i) => own.set({ n: i + 2 })} label="The angle t" />
      <div className="duo">
        <svg ref={svg} viewBox="0 0 340 340" className="art art--square" style={{ maxWidth: 380, margin: "0 auto" }} role="group" aria-label={`One at ${degrees(one)}, w at ${degrees(w)}, ${n} times w at ${degrees(sum)}`}>
          <circle cx={C} cy={C} r={R} className="axis" />
          {ray(one, "axis")}
          {ray(one / n, "axis", "3 5")}
          {ray(w, "hop hop-b")}
          <circle cx={at(0, R)[0]} cy={at(0, R)[1]} r={5} className="bar" />
          <text x={at(0, R + 20)[0]} y={C + 6} className="num--goal">
            0
          </text>
          <circle cx={tx} cy={ty} r={5} className="bar" />
          <text x={at(t, R + 22)[0]} y={at(t, R + 22)[1] + 6} className="cap">
            t
          </text>
          <text x={Number((ux - 13 * Math.sin(turn)).toFixed(2))} y={Number((uy - 13 * Math.cos(turn) + 5).toFixed(2))} className="sym">
            u
          </text>
          <circle cx={sx} cy={sy} r={16} className="goal" strokeDasharray="4 4" />
          <text x={at(one, out)[0]} y={at(one, out)[1] + 6} className="cap">
            1
          </text>
          <text x={at(w, INNER - 32)[0]} y={at(w, INNER - 32)[1] + 6} className="cap">
            w
          </text>
          <Grip svg={svg} x={at(one, R)[0]} y={at(one, R)[1]} now={one * 2.5} min={0} max={360} says={degrees(one)} kind="a" label="The angle that is the 1" move={(x, y) => own.set({ one: near(x, y, 1) })} nudge={(d) => own.set({ one: mod(one + d, TURN) })} />
          <Grip svg={svg} x={at(w, INNER)[0]} y={at(w, INNER)[1]} now={w * 2.5} min={0} max={360} says={degrees(w)} kind="b" label="The product w" move={pullW} nudge={(d) => own.set({ w: mod(w + d, TURN) })} />
        </svg>
        <Say high="13em">
          <p className="big">{sum === t ? "It passes the first test and fails the second." : sum === 0 ? "It passes the second test and fails the first." : "It fails both tests."}</p>
          <p>
            The broken ring shows {Array(n).fill("w").join(" + ")} = {degrees(sum)}.
          </p>
          <p>
            First test: since {Array(n).fill("u").join(" + ")} = 1, this should be <i>t</i> · 1 = <i>t</i>, which is {degrees(t)}. Second test: since {Array(n).fill("t").join(" + ")} = 0, it should be 0 · <i>u</i> = 0.
          </p>
          <p>{sum === t || sum === 0 ? `One place cannot be two. Try another w, or another 1: the 1 does not even occur in what is demanded of ${word} times w.` : `Pull w, until ${word} times w comes to t or to 0.`}</p>
        </Say>
      </div>
    </>
  );
}
