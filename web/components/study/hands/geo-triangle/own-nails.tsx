"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { Dial } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

import { add, area, by, len, mul, parts, unit, V, W, type P, type T } from "./plane";
import { seen } from "./seen";

const v = seen(56, [0, 0]);
const s = Math.sqrt(3) / 2;
const FIRST: [string, P[]][] = [["z³ − 6z − 9", [[3, 0], [-1.5, s], [-1.5, -s]]], ["crooked", [[2, 2], [-2.5, 0.5], [1, -2.5]]], ["nearly equilateral", [[2.5, 0], [-1.25, 2.25], [-1.25, -2]]]];

/** The ellipse in a triangle, drawn by two arrows, and the triangles that share it. */
export default function OwnNails() {
  const [k, choose] = useState(0);
  const [ps, put] = useState<P[]>(FIRST[0][1]);
  const [mode, set] = useState(0);
  const [t, run] = useState(40);
  const { g, Q, P: R } = parts(ps as unknown as T);
  const [q, r] = mode ? [mul(Q, unit(t)), mul(R, unit(-t))] : [Q, R];
  const tri = mode ? [add(g, q, r), add(g, mul(W, q), mul(V, r)), add(g, mul(V, q), mul(W, r))] : ps;
  const curve = (f: number) => Array.from({ length: 73 }, (_, i) => add(g, by(f, mul(q, unit(5 * i))), by(f, mul(r, unit(-5 * i)))));
  const [m, n] = [len(Q), len(R)];
  const w = mul(Q, R);
  const root = by(Math.sqrt(len(w)), unit((Math.atan2(w[1], w[0]) * 90) / Math.PI));
  const [A, B] = [(m + n) / 2, Math.abs(m - n) / 2];
  const one = add(g, by(0.5, mul(Q, unit(t))));
  const tip = add(one, by(0.5, mul(R, unit(-t))));
  const flat = Math.abs(area(ps as unknown as T)) < 1e-9;
  const point = A < 1e-9;
  const nail = Math.sqrt(m * n);
  // So many decimals that a short axis is not shown as 0 and the thread is shown longer than the way between the nails.
  let places = 2;
  while (!flat && places < 9 && (Number(B.toFixed(places)) === 0 || Number((2 * A).toFixed(places)) <= Number((2 * nail).toFixed(places)))) places++;
  const says = point
    ? "Three corners in the same place. The curve in the middle is only this point"
    : flat
      ? "Three points on one line that can be moved. The curve in the middle is only a segment"
      : "A triangle whose corners can be moved, with the ellipse that touches its sides in their middles";
  return (
    <>
      <Choose names={FIRST.map((x) => x[0])} at={k} on={(i) => { choose(i); put(FIRST[i][1]); }} label="A triangle to begin with" />
      <div className="duo duo--even">
        <Field v={v} points={tri} names="abc" step={0.25} move={(i, p) => { choose(-1); if (mode) run(0); put(tri.map((x, j) => (j === i ? p : x))); }} says={`${says}. Coordinates are read out with two decimals, rounded.`}>
          {mode === 1 && <path className="hair hair--dash" d={v.d(curve(1))} />}
          <path className="tri-side" d={v.d(tri)} />
          <path className="with" d={v.d(curve(0.5))} />
          {mode === 0 && <><path className="hair" d={v.d([g, one], false)} /><path className="against" d={v.d([one, tip], false)} /><circle className="spot" cx={v.x(tip)} cy={v.y(tip)} r={4} /></>}
          {[root, by(-1, root)].map((p, i) => <circle key={i} className="spot" cx={v.x(add(g, p))} cy={v.y(add(g, p))} r={5} />)}
        </Field>
        <div className="duo__say" aria-live="polite">
          <Choose names={["two arrows", "turn the triangle"]} at={mode} on={set} label="What to move" />
          <Dial id="nails-turn" label={mode ? <>The parts have turned by {t}°</> : <>The arrows have turned by {t}°</>} value={t} min={0} max={360} step={5} on={run} says={`${t} degrees`} />
          <p>{point ? "The three corners are the same point, and the ellipse is only this point." : flat ? "The three corners are on one line, and the ellipse is only a segment." : `The half axes are ${dec(A, places)} and ${dec(B, places)}. The thread has the length ${dec(2 * A, places)}.`}</p>
          <p>{`The nails are at a distance of ${dec(nail, places)} from the centroid, one on each side, and ${dec(2 * nail, places)} apart. They are the zeros of the derivative. All lengths are rounded.${!flat && Math.min(m, n) < 0.05 * Math.max(m, n) ? " The triangle is almost equilateral." : ""}`}</p>
          {mode === 1 && <p>{point ? "There is nothing to turn." : flat ? "The corners move on a segment twice as long. The first segment and the nails stay." : "The triangle slides along a second ellipse, twice as large. The first ellipse and its nails stay."}</p>}
        </div>
      </div>
    </>
  );
}
