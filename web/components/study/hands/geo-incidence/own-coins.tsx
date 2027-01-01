"use client";

import { useState, type CSSProperties } from "react";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { H, W, view } from "../geo-helly/field";
import { drawing, type P } from "./small";
import "../geo-helly/helly.css";
import "./incidence.css";

const N = 16;
/** Sixteen places in the plane, no three on a line. */
const SPOTS: P[] = Array.from({ length: N }, (_, i) => {
  const [r, w] = [1.6 + 2.2 * ((i * 7) % 5) * 0.25, (i * 2 * Math.PI) / N + 0.13 * (i % 3)];
  return [r * Math.cos(w) * 1.12, r * Math.sin(w)] as const;
});
const EVERY = [...Array(N).keys()];
const FULL = drawing(SPOTS, EVERY);
const CHANCE = [0.25, 0.5, 0.75];
const RUNS = 200;
const v = view(50);

/** All segments between sixteen points. Coins decide which points stay. What becomes of the edges and the crossings? */
export default function OwnCoins() {
  const [k, choose] = useState(1);
  const [on, set] = useState(EVERY);
  const [mean, tell] = useState<number[] | null>(null);
  const p = CHANCE[k];
  const throwAll = () => EVERY.filter(() => Math.random() < p);
  const left = drawing(SPOTS, on);
  const many = () => {
    const t = [0, 0, 0];
    for (let i = 0; i < RUNS; i++) {
      const s = throwAll();
      const d = drawing(SPOTS, s);
      [s.length, d.edges.length, d.crossings].forEach((x, j) => (t[j] += x));
    }
    tell(t.map((x) => x / RUNS));
  };
  const rows = [
    ["points", N, on.length, p],
    ["edges", FULL.edges.length, left.edges.length, p ** 2],
    ["crossings", FULL.crossings, left.crossings, p ** 4],
  ] as const;
  return (
    <>
      <p>Sixteen points are joined in all ways. Throw a coin for each point. With which probability does it stay?</p>
      <Choose
        names={["a quarter", "a half", "three quarters"]}
        at={k}
        on={(i) => {
          choose(i);
          tell(null);
        }}
        label="The probability with which a point stays"
      />
      <div className="duo duo--even">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label={`${on.length} points with ${left.edges.length} edges and ${left.crossings} crossings`}>
          <path className="edge" d={left.edges.map(([a, b]) => v.d([SPOTS[a], SPOTS[b]], false)).join("")} />
          {SPOTS.map((q, i) => (
            <circle key={i} className={on.includes(i) ? "crumb" : "spot"} cx={v.x(q)} cy={v.y(q)} r={on.includes(i) ? 6 : 4} />
          ))}
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "17em" } as CSSProperties}>
          <table className="throws">
            <thead>
              <tr>
                <th />
                <th>all</th>
                <th>left</th>
                <th>expected</th>
                {mean && <th>mean</th>}
              </tr>
            </thead>
            <tbody>
              {rows.map(([name, all, now, q], i) => (
                <tr key={name}>
                  <th scope="row">{name}</th>
                  <td>{all}</td>
                  <td>{now}</td>
                  <td>{dec(all * q, 1)}</td>
                  {mean && <td>{dec(mean[i], 1)}</td>}
                </tr>
              ))}
            </tbody>
          </table>
          {mean && <p>The last column is the mean of {RUNS} throws.</p>}
        </div>
      </div>
      <p className="hands__acts">
        <button type="button" className="drill__link" onClick={() => set(throwAll())}>
          Throw the coins
        </button>
        <button type="button" className="drill__link" onClick={many}>
          Throw {RUNS} times
        </button>
        <button type="button" className="drill__link" onClick={() => set(EVERY)}>
          Bring all back
        </button>
      </p>
    </>
  );
}
