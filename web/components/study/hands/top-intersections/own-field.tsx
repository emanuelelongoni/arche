"use client";

import { useRef, useState } from "react";
import { Choose, Grip, signed } from "../kit";
import { clamp } from "../numbers";
import type { Point } from "../top-singular/turns";
import { arrow, gap, inside, on, turned, type Zero } from "./field";
import "./own-field.css";

const plus = (x: number, y: number): Zero => ({ at: [x, y], sign: 1 });
const pass = (x: number, y: number): Zero => ({ at: [x, y], sign: -1 });
const GIVEN: { name: string; zeros: Zero[] }[] = [
  { name: "one of each", zeros: [plus(180, 200), pass(330, 170)] },
  { name: "twice +1", zeros: [plus(170, 180), plus(300, 240)] },
  { name: "two of each", zeros: [plus(150, 130), plus(320, 270), pass(310, 130), pass(160, 270)] },
];
const [W, H, STEP] = [470, 400, 36];
const [w, h] = [300, 150];
const GRID = Array.from({ length: 13 * 11 }, (_, i): Point => [19 + STEP * (i % 13), 20 + STEP * Math.floor(i / 13)]);
const NEAR = 7;
const times = (n: number) => (!n ? "does not turn in all" : `turns ${Math.abs(n) === 1 ? "once" : Math.abs(n) === 2 ? "twice" : `${Math.abs(n)} times`} ${n > 0 ? "against" : "with"} the clock`);

function Arrow({ at: [x, y], to: [a, b], r, name }: { at: Point; to: Point; r: number; name: string }) {
  const [p, q] = [[x - r * a, y + r * b], [x + r * a, y - r * b]];
  const side = (s: number) => [q[0] - 0.55 * r * a + s * 0.4 * r * b, q[1] + 0.55 * r * b + s * 0.4 * r * a];
  const f = (v: number[]) => v.map((n) => n.toFixed(1)).join(" ");
  return <path className={name} d={`M${f(p)}L${f(q)}M${f(side(1))}L${f(q)}L${f(side(-1))}`} />;
}

/** Zeros of a field and a circle that the reader moves. The arrow is followed around the circle, and its turns are compared with the zeros inside. */
export default function OwnField() {
  const svg = useRef<SVGSVGElement>(null);
  const [zeros, set] = useState(GIVEN[0].zeros);
  const [ring, draw] = useState({ at: [215, 200] as Point, r: 90 });
  const over = gap(zeros, ring) < NEAR;
  const way = turned(zeros, ring);
  const total = Math.round(way.at(-1)!);
  const top = Math.max(1, ...way.map(Math.abs)) * 1.12;
  const height = (v: number) => (h / 2 - (v / top) * (h / 2 - 6)).toFixed(1);
  const within = inside(zeros, ring);
  const [k, l] = [1, -1].map((s) => within.filter((z) => z.sign === s).length);
  const same = zeros.some((z, i) => zeros.some((o, j) => j < i && Math.hypot(o.at[0] - z.at[0], o.at[1] - z.at[1]) < 14));
  const put = (i: number, x: number, y: number) => {
    const at: Point = [clamp(Math.round(x), 24, W - 24), clamp(Math.round(y), 24, H - 24)];
    const near = zeros.find((o, j) => j !== i && Math.hypot(o.at[0] - at[0], o.at[1] - at[1]) < 12);
    set(zeros.map((z, j) => (j === i ? { ...z, at: near ? near.at : at } : z)));
  };
  const shift = (x: number, y: number) => draw({ ...ring, at: [clamp(Math.round(x), 40, W - 40), clamp(Math.round(y), 40, H - 40)] });
  const widen = (r: number) => draw({ ...ring, r: clamp(Math.round(r), 24, 170) });
  return (
    <>
      <p>Zeros with the index 1 and −1. Pull them, or pull the circle by its centre and its size by the dot on it. Begin with</p>
      <Choose names={GIVEN.map((g) => g.name)} at={GIVEN.findIndex((g) => g.zeros.map((z) => z.at).join() === zeros.map((z) => z.at).join())} on={(i) => set(GIVEN[i].zeros)} label="Zeros to begin with" />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square windfield" role="group" aria-label={over ? "A field of arrows. The circle goes through a zero." : `A field of arrows. Along the circle the arrow ${times(total)}.`}>
          {GRID.map((p, i) => {
            const to = arrow(zeros, p);
            return to && <Arrow key={i} at={p} to={to} r={9} name="wind" />;
          })}
          <circle className="shore" cx={ring.at[0]} cy={ring.at[1]} r={ring.r} data-hit={over || undefined} />
          {!over &&
            Array.from({ length: 16 }, (_, i) => {
              const to = arrow(zeros, on(ring, i / 16));
              return to && <Arrow key={i} at={on(ring, i / 16)} to={to} r={13} name="followed" />;
            })}
          <Grip svg={svg} x={ring.at[0]} y={ring.at[1]} now={Math.round(ring.at[0])} min={40} max={W - 40} says={`${ring.at[0]} to the right, ${H - ring.at[1]} up`} kind="b" label="The centre of the circle" move={shift} nudge={(d, upright) => (upright ? shift(ring.at[0], ring.at[1] - 8 * d) : shift(ring.at[0] + 8 * d, ring.at[1]))} />
          <Grip svg={svg} x={ring.at[0] + ring.r} y={ring.at[1]} now={ring.r} min={24} max={170} says={`radius ${ring.r}`} kind="b" label="The size of the circle" move={(x, y) => widen(Math.hypot(x - ring.at[0], y - ring.at[1]))} nudge={(d) => widen(ring.r + 6 * d)} />
          {zeros.map(({ at: [x, y], sign }, i) => (
            <g key={i} className="nought" data-pass={sign < 0 || undefined}>
              <Grip svg={svg} x={x} y={y} now={x} min={24} max={W - 24} says={`${x} to the right, ${H - y} up`} kind="a" label={`Zero ${i + 1}, with the index ${signed(sign)}`} move={(a, b) => put(i, a, b)} nudge={(d, upright) => (upright ? put(i, x, y - 13 * d) : put(i, x + 13 * d, y))} />
              <text x={x} y={y - 17}>
                {sign > 0 ? "+1" : "−1"}
              </text>
            </g>
          ))}
        </svg>
        <div>
          <svg viewBox={`0 0 ${w} ${h}`} className="art angle" role="img" aria-label="How far the arrow has turned on the way around the circle.">
            {Array.from({ length: 2 * Math.floor(top) + 1 }, (_, i) => i - Math.floor(top)).map((n) => (
              <g key={n}>
                <path className="level" data-zero={!n || undefined} d={`M24 ${height(n)}H${w}`} />
                <text x={17} y={Number(height(n)) + 5}>
                  {signed(n)}
                </text>
              </g>
            ))}
            {!over && (
              <>
                <path className="heap" d={`M${way.map((v, i) => `${(24 + (i / 360) * (w - 32)).toFixed(1)} ${height(v)}`).join("L")}`} />
                <circle className="last" cx={w - 8} cy={height(total)} r={5} />
              </>
            )}
          </svg>
          <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
            {over ? (
              <>
                <p className="big">The circle goes through a zero.</p>
                <p>There the arrow has no direction, and its turns cannot be counted.</p>
              </>
            ) : (
              <>
                <p className="big">The arrow {times(total)}.</p>
                <p>
                  {within.length ? (
                    <>
                      Inside there {within.length === 1 ? "is" : "are"} {[k && `${k} with +1`, l && `${l} with −1`].filter(Boolean).join(" and ")}, so the sum is {signed(k - l)}.
                    </>
                  ) : (
                    "There is no zero inside."
                  )}{" "}
                  {same ? "Two zeros lie on the same place. Draw a small circle around them to see the index of the zero that they form together." : "The curve shows how far the arrow has turned, from the dot on the circle back to it."}
                </p>
              </>
            )}
          </div>
        </div>
      </div>
    </>
  );
}
