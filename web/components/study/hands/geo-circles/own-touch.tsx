"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { Choose } from "../kit";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import "../geo-triangle/triangle.css";
import { circle, coins, len, sub, touching, trace } from "./round";

const PAIRS: [string, number[]][] = [["all alike", [1, 1, 1]], ["first", [-1, 1, 1]], ["second", [1, -1, 1]], ["third", [1, 1, -1]]];
/** Three coins that are pushed together, and the circles that touch all of them. */
export default function OwnTouch() {
  const [i, choose] = useState(1);
  const [t, push] = useState(0);
  const cs = coins(t);
  const found = touching(cs, [1, 1, 1], PAIRS[i][1]).sort((x, y) => y.rho - x.rho);
  const isCoin = found.map(({ x, rho }) => cs.findIndex((c) => len(sub(c, x)) < 0.02 && Math.abs(Math.abs(rho) - 1) < 0.02));
  const lost = isCoin.some((k) => k >= 0);
  const size = Math.max(3.4, ...found.map(({ x, rho }) => Math.max(Math.abs(x[0] - 1.6), Math.abs(x[1] - 1.6)) + Math.abs(rho)));
  const v = seen(Math.min(52, 190 / size), [1.6, 1.6]);
  return (
    <>
      <Choose names={PAIRS.map((x) => x[0])} at={i} on={choose} label="Which coin is touched in the other way" />
      <Dial id="touch-push" label="Push the coins together" value={t} min={0} max={1} step={0.02} on={push} says={`${Math.round(100 * t)} percent`} />
      <div className="duo duo--even">
        <Sheet says={lost ? "Three coins. Both solutions are now one of the coins itself, and no circle is counted here" : "Three coins and two circles that touch all of them"}>
          {cs.map((c, j) => <g key={j}><path className="ball" d={trace(v, circle(c, 1))} /><text className="mark" x={v.x(c) - 5} y={v.y(c) + 6}>{j + 1}</text></g>)}
          {found.map(({ x, rho }, j) => <path key={j} className={rho > 0 ? "with" : "against"} d={trace(v, circle(x, Math.abs(rho)))} />)}
        </Sheet>
        <div className="duo__say" aria-live="polite">
          {found.map(({ rho }, j) => <p key={j}>{rho > 0 ? "One circle" : "Another circle, with the opposite signs,"} has the radius {dec(Math.abs(rho), 3)}.</p>)}
          {lost ? <p>Both are now the coin {isCoin.find((k) => k >= 0)! + 1} itself. It does not count.</p> : t === 1 ? <p>The coins touch each other, and these two circles remain.</p> : <p>Each of the four choices gives two circles, eight together.</p>}
        </div>
      </div>
    </>
  );
}
