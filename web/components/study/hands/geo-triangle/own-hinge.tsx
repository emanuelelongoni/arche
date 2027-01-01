"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import type { P } from "./plane";
import { seen } from "./seen";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

const RODS = [[5, 5], [4, 3], [6, 3]] as const;

/** Two rods and a hinge: the distance of the free ends, the area, and the other opening with the same area. */
export default function OwnHinge() {
  const [k, choose] = useState(0);
  const [a, b] = RODS[k];
  const [t, open] = useState(6);
  const [low, high] = [Math.abs(a - b), a + b];
  const at = Math.min(Math.max(t, low), high);
  const sixteen = (x: number) => Math.max(0, 4 * a * a * b * b - (a * a + b * b - x * x) ** 2);
  const F = Math.sqrt(sixteen(at)) / 4;
  const other = Math.sqrt(Math.max(0, 2 * (a * a + b * b) - at * at));
  const v = seen(34, [0, 1.6]);
  /** The middle of the thread is at 0, and the hinge is not below the thread. */
  const bent = (x: number): [P, P, P] => {
    if (x < 1e-9) return [[0, 0], [0, 0], [0, a]];
    const p = (x * x + a * a - b * b) / (2 * x);
    return [[-x / 2, 0], [x / 2, 0], [p - x / 2, Math.sqrt(Math.max(0, a * a - p * p))]];
  };
  const [l, r, h] = bent(at);
  const twin = bent(other);
  const same = Math.abs(other - at) < 0.05;
  const right = Math.abs(at * at - a * a - b * b) < 0.05 * at;
  const none = F < 1e-6;
  /** A number that is exact with two decimals, or its rounded value with a word that says so. */
  const about = (x: number) => `${Math.abs(x * 100 - Math.round(x * 100)) < 1e-6 ? "" : "about "}${dec(x, 2)}`;
  /** The root of a number that has at most two decimals. */
  const root = (x: number) => {
    const y = Math.sqrt(x);
    return Math.abs(y * 10 - Math.round(y * 10)) < 1e-6 ? dec(y, 1) : `√${dec(x, 2)}`;
  };
  const best = Math.abs(at * at - a * a - b * b) < 1e-6;
  const says = none
    ? "The rods lie in one line. There is no area."
    : right
      ? best
        ? "The angle is right. No opening gives a larger area."
        : `The angle is nearly right. The area is largest if the ends are ${root(a * a + b * b)} apart.`
      : `The ends are ${dec(at, 1)} apart. The area is ${about(F)}, and with the ends ${root(2 * (a * a + b * b) - at * at)} apart it would be the same.`;
  return (
    <>
      <Choose names={RODS.map(([p, q]) => `${p} and ${q}`)} at={k} on={(i) => { choose(i); open(i === 0 ? 6 : i === 1 ? 3 : 5); }} label="The lengths of the rods" />
      <Dial id="hinge" label="Distance of the free ends" value={at} min={low} max={high} step={0.1} on={open} says={dec(at, 1)} />
      <div className="duo duo--even">
        <Sheet says={says}>
          {!none && !same && <path className="hair hair--dash" d={v.d(twin)} />}
          <path className="body" d={v.d([l, r, h])} />
          <path className="hair" d={v.d([l, r], false)} />
          <path className="tri-side" style={{ strokeWidth: 4 }} d={v.d([l, h, r], false)} />
          <circle className="spot" cx={v.x(h)} cy={v.y(h)} r={6} />
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <p className="big">{about(F)}</p>
          <p>{says}</p>
          <p>
            {a}² + {b}² − {dec(at, 1)}² = {dec(a * a + b * b - at * at, 2)}. {right || none ? "" : `For the other opening the same number has the opposite sign.`}
          </p>
        </div>
      </div>
    </>
  );
}
