"use client";

import { useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp, dec } from "../numbers";
import { helper, ofPoint, room, type Covering } from "./room";
import "./margins.css";

const GIVEN: { name: string; k: Covering }[] = [
  { name: "the sets of the opening", k: { zero: true, thin: false } },
  { name: "thinner sets", k: { zero: true, thin: true } },
  { name: "thinner sets, without 0", k: { zero: false, thin: true } },
];
// The window shows the numbers up to WIDE, and heights up to TALL.
const [L, R, FLOOR, TOP, LINE] = [40, 610, 200, 20, 252];
const VIEWS = [
  { name: "up to 0.4", wide: 0.4 },
  { name: "up to 0.04", wide: 0.04 },
];

/** Above each point stands the room that it has in the best of the sets. Does a level fit under the whole curve? */
export default function Margins() {
  const [at, choose] = useState(0);
  const [view, zoom] = useState(0);
  const [y, setY] = useState(0.15);
  const [level, setLevel] = useState(0.08);
  const svg = useRef<SVGSVGElement>(null);
  const k = GIVEN[at].k;
  const { wide } = VIEWS[view];
  // Close to 0 the set of 0 gives much room, so there the window has to be higher.
  const tall = view && k.zero ? 0.12 : wide * 0.35;
  const [X, H] = [(x: number) => L + ((R - L) * x) / wide, (h: number) => FLOOR - ((FLOOR - TOP) * h) / tall];
  const n = 240;
  // The poorest points of the coverings, 1/20 and 1/16, are among the points that are compared, if the window shows them.
  const xs = [...Array.from({ length: n + 1 }, (_, i) => (i / n) * wide), 1 / 20, 1 / 16].filter((x) => x <= wide).sort((a, b) => a - b).filter((x) => k.zero || x > 0);
  // Without 0 the curve is drawn down to its end at 0, which does not belong to it.
  const d = (k.zero ? "" : `M${X(0).toFixed(1)} ${H(0).toFixed(1)}`) + xs.map((x, i) => `${i || !k.zero ? "L" : "M"}${X(x).toFixed(1)} ${H(Math.min(room(k, x), 1.2 * tall)).toFixed(1)}`).join("");
  const p = clamp(y, k.zero ? 0 : wide / 200, wide);
  // The largest common margin, which is hard to hit by hand: close to it one means it. The level is compared, drawn and named with four decimals.
  const common = k.zero ? (k.thin ? 0.0375 : 0.05) : 0;
  const h = Math.abs(level - common) < tall / 150 ? common : Math.round(clamp(level, tall / 100, tall) * 1e4) / 1e4;
  // Without 0 the room of y is 3y/5 in both windows, so exactly the points below 5h/3 have less room than h.
  const poor = k.zero ? xs.filter((x) => room(k, x) < h - 1e-12) : [0, Math.min(wide, (5 * h) / 3)];
  const best = room(k, p);
  const c = helper(k, p);
  const [a, b] = ofPoint(k, c);
  const say = (v: number) => dec(v, 4);
  const cut = (x: number) => clamp(X(x), L, R + 14);
  return (
    <>
      <p>Pull the point along the line. Pull the level up and down. Can it lie under the whole curve?</p>
      <Choose names={GIVEN.map((g) => g.name)} at={at} on={choose} label="The covering" />
      <div>
        <Choose names={VIEWS.map((v) => v.name)} at={view} on={(i) => (zoom(i), setY(VIEWS[i].wide * 0.35), setLevel(VIEWS[i].wide * 0.2))} label="How much of the interval is shown" />
      </div>
      <svg ref={svg} viewBox="0 0 640 290" className="art margins" role="group" aria-label="The room of each point">
        <clipPath id="margins-window">
          <rect x={L} y={0} width={R - L + 14} height={FLOOR + 2} />
        </clipPath>
        <g clipPath="url(#margins-window)">
          {poor.length > 0 && <rect className="under" x={X(poor[0])} y={H(h)} width={Math.max(3, X(poor[poor.length - 1]) - X(poor[0]))} height={FLOOR - H(h)} />}
          <path className="room" d={d} />
        </g>
        <path className="guide" d={`M${L} ${FLOOR}H${R + 14}`} />
        <path className="level" d={`M${L} ${H(h)}H${R}`} />
        <path className="guide" d={`M${L} ${LINE}H${R + 14}`} />
        <path className="helper" d={`M${cut(a)} ${LINE}H${cut(b)}`} />
        <path className="ball" d={`M${cut(p - best)} ${LINE - 9}V${LINE + 9}M${cut(p - best)} ${LINE}H${cut(p + best)}M${cut(p + best)} ${LINE - 9}V${LINE + 9}`} />
        <path className="guide" d={`M${X(p)} ${LINE}V${H(Math.min(best, tall))}`} />
        <Grip svg={svg} x={R} y={H(h)} now={Math.round(h * 1e4)} min={0} max={Math.round(tall * 1e4)} says={dec(h, 4)} kind="b" label="The level" move={(_, v) => setLevel(clamp(((FLOOR - v) / (FLOOR - TOP)) * tall, tall / 100, tall))} nudge={(t) => setLevel(clamp(h + (t * tall) / 70, tall / 100, tall))} />
        <Grip svg={svg} x={X(p)} y={LINE} now={Math.round(p * 1e4)} min={0} max={Math.round(wide * 1e4)} says={say(p)} kind="a" label="The point" move={(x) => setY(clamp(((x - L) / (R - L)) * wide, 0, wide))} nudge={(t) => setY(clamp(p + (t * wide) / 80, 0, wide))} />
        <text x={L} y={LINE + 34}>
          0
        </text>
        <text x={R} y={LINE + 34}>
          {wide}
        </text>
      </svg>
      <div className="duo__say" aria-live="polite" style={{ "--say": "6em" } as React.CSSProperties}>
        <p className="big">{poor.length ? (k.zero ? `The level ${dec(h, 4)} is greater than ${k.thin ? "3/80 = 0.0375" : "1/20 = 0.05"}. So it is not a margin for all points.` : `The level ${dec(h, 4)} fails at every point y with 0 < y < 5/3 · ${dec(h, 4)}.`) : view ? "In this window every point has so much room." : `The level ${dec(h, 4)} is a margin for all points.`}</p>
        <p>
          The point at about {say(p)} has room for about {say(best)}, in the set of {c === 0 ? "0" : c === 1 ? "1" : `about ${say(c)}`}.{" "}
          {k.zero ? (k.thin ? "The poorest point is 1/16, with room for 3/80 = 0.0375." : "The poorest point is 1/20, with room for 1/20.") : "Towards 0 the room shrinks with the point, and no level lies under the whole curve."}
        </p>
      </div>
    </>
  );
}
