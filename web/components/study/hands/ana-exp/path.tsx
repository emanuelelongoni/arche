"use client";

import { useState } from "react";
import { Choose, Scrub } from "../kit";
import { dec } from "../numbers";
import { round, Said } from "../ana-shared/plot";
import { faithful, partial, type Point } from "./growing";

const [W, H, R] = [520, 430, 118];
const at = ([x, y]: Point) => `${round(W / 2 + x * R)} ${round(H / 2 - y * R)}`;
const far = ([x, y]: Point) => Math.abs(x) > 6 || Math.abs(y) > 6;

/** The point of the two broken-off sums. It follows the point on the circle for a while and then loses it. */
export default function Path() {
  const [n, terms] = useState(5);
  const [now, go] = useState(16);
  const t = now / 10;
  const way: Point[] = [];
  for (let u = 0; u <= t + 1e-9; u += 0.04) {
    const p = partial(u, n);
    way.push(p);
    if (far(p)) break;
  }
  const p = partial(t, n);
  if (!far(way[way.length - 1])) way.push(p);
  const c: Point = [Math.cos(t), Math.sin(t)];
  const d = Math.hypot(p[0] - c[0], p[1] - c[1]);
  const till = faithful(n, 0.01);
  const small = d < 0.0000005 ? "less than a millionth" : d < 0.01 ? dec(d, 6) : dec(d, 2);
  return (
    <>
      <p>
        How many terms keep the point within one hundredth of the ring for one full turn, that is, up to the time 2π? Take the first <Scrub value={n} min={2} max={40} px={10} label="How many terms" on={terms} /> terms of both sums together, and let the time run from 0 to <Scrub value={now} min={0} max={126} px={5} label="The time" show={(v) => dec(v / 10, 1)} on={go} />.
      </p>
      <Choose names={["about a quarter round", "about half round", "about once round", "about twice round"]} at={[16, 31, 63, 126].indexOf(now)} on={(i) => go([16, 31, 63, 126][i])} label="How far" />
      <div className="duo">
        <svg viewBox={`0 0 ${W} ${H}`} className="art art--square" role="img" aria-label="The circle, and the way of the point that the broken-off sums give">
          <path className="rl-thin" d={`M0 ${H / 2}H${W}M${W / 2} 0V${H}`} />
          <circle className="rl-thin" cx={W / 2} cy={H / 2} r={R} />
          <svg x="0" y="0" width={W} height={H} viewBox={`0 0 ${W} ${H}`}>
            <path className="rl-a" d={`M${way.map(at).join("L")}`} />
            {!far(p) && <circle className="rl-dot" cx={round(W / 2 + p[0] * R)} cy={round(H / 2 - p[1] * R)} r={7} />}
          </svg>
          <circle className="rl-open" cx={round(W / 2 + c[0] * R)} cy={round(H / 2 - c[1] * R)} r={11} fillOpacity={0} />
        </svg>
        <Said tall="14em">
          <p className="big">{d < 0.01 ? "In the ring, as far as one can see." : d < 0.25 ? "It begins to leave the ring." : "It has lost the ring."}</p>
          <p>
            The ring is the point that runs on the circle with the speed 1. At the time {dec(t, 1)} the distance from it is {small}.
          </p>
          <p>
            With {n} terms the distance stays below one hundredth up to the time {dec(Math.floor(till * 10) / 10, 1)}. {n < 40 ? "Take one more." : "More terms carry it still farther, and no number of terms is enough for all times."}
          </p>
        </Said>
      </div>
    </>
  );
}
