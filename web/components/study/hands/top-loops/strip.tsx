"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { band, rim, rounds, seen, type P3 } from "./band";
import "./strip.css";

const P = (p: P3) => [320 + 165 * p[0], 160 - 165 * p[1]];
const M = 96;
const [L, W, Y] = [60, 520, 350];

/** A walk along the rim of a band with some half twists. */
export default function Strip() {
  const [twists, setTwists] = useState(1);
  const [at, setAt] = useState(12);
  const svg = useRef<SVGSVGElement>(null);
  const need = rounds(twists);
  const STEP = 24;
  const last = need * STEP;
  const now = Math.min(at, last);
  const move = (n: number) => setAt(Math.min(last, Math.max(0, Math.round(n))));
  const quads = Array.from({ length: M }, (_, k) => {
    const [a, b] = [k / M, (k + 1) / M];
    const c = [band(twists, a, -1), band(twists, a, 1), band(twists, b, 1), band(twists, b, -1)].map(seen);
    const [x1, y1, x2, y2] = [...P(c[1]), ...P(c[2])];
    const [u1, v1, u2, v2] = [...P(c[0]), ...P(c[3])];
    const turn = (x1 - u1) * (v2 - v1) - (y1 - v1) * (u2 - u1);
    return { k, near: c.reduce((s, q) => s + q[2], 0), d: `M${c.map((q) => P(q).map((v) => v.toFixed(1)).join(" ")).join("L")}Z`, side: turn > 0, edges: `M${x1.toFixed(1)} ${y1.toFixed(1)}L${x2.toFixed(1)} ${y2.toFixed(1)}M${u1.toFixed(1)} ${v1.toFixed(1)}L${u2.toFixed(1)} ${v2.toFixed(1)}` };
  }).sort((p, q) => p.near - q.near);
  const way = Array.from({ length: now * 4 + 1 }, (_, k) => P(seen(rim(twists, k / 4 / STEP))).map((v) => v.toFixed(1)).join(" ")).join("L");
  const [sx, sy] = P(seen(rim(twists, 0)));
  const [px, py] = P(seen(rim(twists, now / STEP)));
  const names = ["no twist", "1 half twist", "2 half twists", "3 half twists"];
  const home = now === last;
  return (
    <>
      <p>Walk along the rim of the band. After how many rounds about the middle are you back?</p>
      <Choose names={names} at={twists} on={(t) => (setTwists(t), setAt(12))} label="How the band is twisted" />
      <svg ref={svg} viewBox="0 -16 640 401" className="art strip" role="group" aria-label="A closed band, and a walk along its rim">
        {quads.map((q) => (
          <g key={q.k}>
            <path className={q.side ? "face" : "face back"} d={q.d} />
            <path className="rim" d={q.edges} />
          </g>
        ))}
        <path className="walked" d={`M${way}`} />
        <circle className="start" cx={sx} cy={sy} r="7" />
        <circle className="walker" cx={px} cy={py} r="8" />
        <path className="guide" d={`M${L} ${Y}H${L + (W * need) / 2}`} />
        {Array.from({ length: need + 1 }, (_, k) => (
          <text key={k} x={L + (W * k) / 2} y={Y + 30} textAnchor="middle">
            {k}
          </text>
        ))}
        <Grip svg={svg} x={L + (W * now) / (2 * STEP)} y={Y} now={now} min={0} max={last} says={`${now} of ${last} steps`} kind="b" label="The walk along the rim" move={(x) => move(((x - L) * 2 * STEP) / W)} nudge={(d) => move(now + d)} />
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6.2em" } as React.CSSProperties}>
        <p className="big">
          {now === 0 ? "Here the walk begins" : home ? `Back after ${need === 1 ? "one round" : "two rounds"}` : now === STEP ? "One round, and you are opposite the place where you began" : `${now < STEP ? "In the first round" : "In the second round"}`}
        </p>
        <p>{need === 2 ? "The band has one rim. Pulled to the middle, it goes twice around." : "The band has two rims. Pulled to the middle, each goes once around."}</p>
      </div>
    </>
  );
}
