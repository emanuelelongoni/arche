"use client";

import { useState } from "react";
import { Choose, Frac, Scrub } from "../kit";
import { strands } from "./glue";
import "./glue.css";

const SIZES = [4, 6, 8, 12];

/** The points over ℤ/m at the heights ka/m + n. The reader looks for the staircases. */
export default function Stairs() {
  const [i, choose] = useState(1);
  const [a, setA] = useState(2);
  const [j, follow] = useState(0);
  const m = SIZES[i];
  const all = strands(a, m, 3);
  const now = Math.min(j, all.length - 1);
  const step = (all[now][1].k - all[now][0].k + m) % m;
  // Turned a little, so that points at the front and at the back never fall on one another.
  const turn = (k: number) => (2 * Math.PI * k) / m + Math.PI / 36;
  const at = ({ h, k }: { h: number; k: number }) => {
    const w = turn(k);
    return [(130 + 92 * Math.sin(w)).toFixed(1), (262 - 72 * h + 24 * Math.cos(w)).toFixed(1)];
  };
  return (
    <>
      <Choose names={SIZES.map((s) => `ℤ/${s}`)} at={i} on={(s) => (choose(s), setA(Math.min(a, SIZES[s] - 1)), follow(0))} label="The group below the building" />
      <p className="mg-eq">
        1 goes to <Scrub value={a} min={0} max={m - 1} label="Which part of a turn" on={(n) => (setA(n), follow(0))} />⁄{m} of a turn
      </p>
      <div className="duo">
        <svg viewBox="-24 0 284 326" className="mg" style={{ maxWidth: 320 }} role="img" aria-label={`${all.length} parts, each with ${m / all.length} points on a floor`}>
          {[0, 1, 2, 3].map((f) => <ellipse key={f} cx={130} cy={262 - 72 * f} rx={92} ry={24} className="g" />)}
          {[0, 1, 2, 3].map((f) => <text key={f} x={-12} y={267 - 72 * f}>{f}</text>)}
          {Array.from({ length: m }, (_, k) => Math.cos(turn(k)) > -0.6 && <text key={k} className="k" x={(130 + 112 * Math.sin(turn(k))).toFixed(1)} y={(267 + 44 * Math.cos(turn(k))).toFixed(1)}>{k}</text>)}
          <path d={`M${all[now].map((p) => at(p).join(" ")).join("L")}`} className="l" />
          {all.map((s, l) => s.map((p, q) => <circle key={`${l} ${q}`} cx={at(p)[0]} cy={at(p)[1]} r={3.5} className={l === now ? "a" : "r"} />))}
        </svg>
        <div className="duo__say" aria-live="polite">
          <p>Up to whole numbers the height over <i>k</i> is the turn to which <i>k</i> goes. The thick line begins at the height 0 over <i>k</i> = {all[now][0].k} and always repeats the same step, one that climbs as little as possible.</p>
          <p>On the left stand the heights. Round the lowest ring stand the <i>k</i>, without those at the back.</p>
          <p className="big">{a === 0 ? "One climbs straight up and never comes over another k." : <>Each step adds {step} to <i>k</i>, counted modulo {m}, and climbs <Frac n={all.length} d={m} />.</>}</p>
          {a > 0 && <p>In the drawing the line can pass over a point before it reaches it, or after. The step says in which order the points come.</p>}
          <p>On each floor one meets {m / all.length} of the {m} points.</p>
          {all.length > 1 && <p><button type="button" className="btn" onClick={() => follow((now + 1) % all.length)}>Begin at another point at the height 0</button></p>}
        </div>
      </div>
    </>
  );
}
