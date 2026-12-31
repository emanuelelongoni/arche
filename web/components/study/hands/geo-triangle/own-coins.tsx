"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { Choose } from "../kit";
import { add, by, dot, foot, sub, unit, type P } from "./plane";
import { seen } from "./seen";
import "../geo-helly/helly.css";
import "../geo-conics/conics.css";
import "./triangle.css";

const v = seen(58, [0, 0]);
const R = 1.35;

/** Three equal circles through one point, and the fourth one. */
export default function OwnCoins() {
  const [at, turn] = useState([100, 215, 330]);
  const [show, see] = useState(0);
  const c = at.map((t) => by(R, unit(t)));
  const s = add(...c);
  const corner = [0, 1, 2].map((i) => sub(s, c[i]));
  const zero: P = [0, 0];
  const gap = (i: number, j: number) => { const d = Math.abs(at[i] - at[j]) % 360; return Math.min(d, 360 - d); };
  const touch = [[0, 1], [1, 2], [0, 2]].some(([i, j]) => gap(i, j) === 180);
  const equal = [[0, 1], [1, 2], [0, 2]].some(([i, j]) => gap(i, j) === 0);
  const height = (i: number) => foot(corner[i], corner[(i + 1) % 3], corner[(i + 2) % 3]);
  const straight = [0, 1, 2].some((i) => Math.abs(dot(sub(corner[(i + 1) % 3], corner[i]), sub(corner[(i + 2) % 3], corner[i]))) < 1e-9);
  const says = equal
    ? "Some of the coins lie exactly on each other. Then they share their whole rim, and there is no single new point for them. Turn the coins until all three lie at different places."
    : show === 0
      ? touch
        ? "Two of the coins only touch at the marked point, and one of the new points has fallen on it. The fourth coin still fits."
        : "The three coins pass through the marked point. The fourth one fits on the three new points."
      : show === 1
        ? touch
          ? "One corner of the triangle is the marked point. Its altitude is the perpendicular from there to the opposite side, and the two other altitudes meet it in the marked point."
          : "The lines from the new points through the marked point are perpendicular to the opposite sides."
        : straight
          ? "There is a right angle, and several of the nine points have become equal."
          : "The middles of the sides, the feet of the altitudes and the middles between the corners and the marked point lie on one circle with half the radius of the coin.";
  const small = by(0.5, s);
  return (
    <>
      {["first", "second", "third"].map((n, i) => (
        <Dial key={n} id={`coin-${i}`} label={`Turn the ${n} coin`} value={at[i]} min={0} max={360} step={5} on={(x) => turn(at.map((y, j) => (j === i ? x : y)))} says={`${at[i]} degrees`} />
      ))}
      <div className="duo duo--even">
        <Sheet says={says}>
          {show < 2 && c.map((p, i) => <circle key={i} className="coin" cx={v.x(p)} cy={v.y(p)} r={R * v.s} />)}
          {!equal && <circle className={show < 2 ? "coin coin--last" : "hair"} cx={v.x(s)} cy={v.y(s)} r={R * v.s} />}
          {!equal && show > 0 && (
            <>
              <path className="tri-side" d={v.d(corner)} />
              {[0, 1, 2].map((i) => <path key={i} className="hair hair--dash" d={v.d([corner[i], height(i), zero], false)} />)}
            </>
          )}
          {!equal && show === 2 && (
            <>
              <circle className="coin coin--last" cx={v.x(small)} cy={v.y(small)} r={(R * v.s) / 2} />
              {[0, 1, 2].flatMap((i) => [height(i), by(0.5, corner[i]), by(0.5, add(corner[(i + 1) % 3], corner[(i + 2) % 3]))]).map((p, i) => <circle key={i} className="crumb" cx={v.x(p)} cy={v.y(p)} r={4} />)}
            </>
          )}
          {!equal && corner.map((p, i) => <circle key={i} className="spot" cx={v.x(p)} cy={v.y(p)} r={6} />)}
          <circle className="tick" cx={v.x(zero)} cy={v.y(zero)} r={6} />
        </Sheet>
        <div className="duo__say" aria-live="polite">
          <Choose names={["the coins", "the altitudes", "nine points"]} at={show} on={see} label="What to show" />
          <p>{says}</p>
        </div>
      </div>
    </>
  );
}
