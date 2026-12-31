"use client";

import { useState } from "react";
import { Field } from "../geo-helly/field";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { add, area, centroid, len, mul, parts, roads, sub, V, W, well, type P, type T } from "./plane";
import { seen } from "./seen";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

const v = seen(62, [0, 0]);
const TOWNS: [string, T][] = [
  ["1, 2 and 3", [[1, 0], [-1, Math.sqrt(3)], [-1.5, -1.5 * Math.sqrt(3)]]],
  ["wide apart", [[0, 2.4], [-2.8, -1.8], [2.8, -1.8]]],
  ["one large angle", [[0, 0.4], [-3, -0.7], [3, -0.7]]],
];
/** The sheet for the chain. It holds the chain for every place that the drawing allows, for all three choices of towns. */
const [ACROSS, DOWN, scale] = [106, 152, 29];
const near = (p: P): P => [Math.round(p[0] * 10) / 10, Math.round(p[1] * 10) / 10];

/** The reader looks for the place with the shortest roads. Below, the roads are turned and laid end to end. */
export default function OwnWell() {
  const [k, choose] = useState(0);
  const t = TOWNS[k][1];
  const [p, put] = useState<P>(near(centroid(TOWNS[0][1])));
  const o = (area(t) > 0 ? t : [t[0], t[2], t[1]]) as T;
  const bound = 3 * len(parts(o).Q);
  const S = roads(t, p);
  const best = well(t);
  const least = roads(t, best.at);
  const chain = [sub(o[0], p), mul(V, sub(o[1], p)), mul(W, sub(o[2], p))];
  // The chain is laid on a sheet of its own, with its two ends on a level line.
  const total = add(...chain);
  const level = mul([1 / len(total), 0], [total[0], -total[1]]);
  const steps = chain.map((q) => mul(level, q));
  const walk = steps.reduce<P[]>((w, q) => [...w, add(w[w.length - 1], q)], [[0, 0]]);
  const path = (ps: P[]) => "M" + ps.map((q) => `${(ACROSS + q[0] * scale).toFixed(1)} ${(DOWN - q[1] * scale).toFixed(1)}`).join("L");
  const lost = S - bound;
  const says =
    len(sub(p, best.at)) < 1e-6
      ? best.corner >= 0
        ? "This is the best place: the town with the large angle. Even here the chain is not straight."
        : "This is the best place. The chain is straight, and nothing is lost."
      : S - least < 0.006
        ? "You are very close to the best place. Less than a hundredth is lost compared with it."
      : `The roads are ${dec(S, 2)} long together. The ends of the chain are ${dec(bound, 2)} apart, wherever the well is. So ${dec(lost, 2)} is lost on the way.`;
  return (
    <>
      <Choose names={TOWNS.map((x) => x[0])} at={k} on={(i) => { choose(i); put(near(centroid(TOWNS[i][1]))); }} label="The towns" />
      <div className="duo duo--even">
        <Field v={v} points={[p]} names="p" step={0.1} kinds={["b"]} move={(_, q) => put(q)} says="Three towns and a well that can be moved">
          <path className="hair hair--dash" d={v.d(t)} />
          {o.map((q, i) => <path key={i} className={["with", "against", "tri-side"][i]} d={v.d([p, q], false)} />)}
          {t.map((q, i) => <circle key={i} className="crumb" cx={v.x(q)} cy={v.y(q)} r={7} />)}
        </Field>
        <div className="duo__say">
          <svg viewBox="0 0 440 330" className="art art--cut" role="img" aria-label="The three roads, turned and laid end to end">
            <path className="hair hair--dash" d={path([[0, 0], [bound, 0]])} />
            {[0, 1, 2].map((i) => <path key={i} className={["with", "against", "tri-side"][i]} d={path([walk[i], walk[i + 1]])} />)}
            {walk.map((q, i) => <circle key={i} className="spot" cx={(ACROSS + q[0] * scale).toFixed(1)} cy={(DOWN - q[1] * scale).toFixed(1)} r={3.5} />)}
          </svg>
          <p aria-live="polite">{says}</p>
          <p>
            <button type="button" className="drill__link" onClick={() => put(best.at)}>
              Go to the best place
            </button>
          </p>
        </div>
      </div>
    </>
  );
}
