"use client";

import { useState } from "react";
import { Dial, Sheet } from "../geo-conics/parts";
import { dec } from "../numbers";
import { seen } from "../geo-triangle/seen";
import "../geo-triangle/triangle.css";
import { centre, circle, line, trace, turnIn, type P, type V } from "./round";

const left = seen(170);
const right = seen(100, [0.75 - 1, 0]);
const c: P = [-1, 0];
const N = circle(c, 1);
const WALLS = [line([1, 0], -0.5), line([1, 0], 0)];

/** The chain between two circles, and the same as a stack of equal coins. */
export default function OwnChain() {
  const [t, slide] = useState(0);
  const coins: V[] = Array.from({ length: 41 }, (_, j) => circle([-0.25, (j - 20 + t) / 2], 0.25));
  const chain = coins.map((k) => turnIn(N, k));
  const marked = 20;
  const h = Math.abs(t);
  return (
    <>
      <Dial id="chain-slide" label={<>Push the stack by {dec(t, 1)} coins</>} value={t} min={-3} max={3} step={0.1} on={slide} says={dec(t, 1)} />
      <div className="duo duo--even">
        <Sheet says="The chain of circles between the large circle and the left half">
          {chain.map((k, j) => <path key={j} className={j === marked ? "coin coin--last" : "coin"} d={trace(left, k)} />)}
          <path className="with" d={trace(left, circle([0, 0], 1))} />
          <path className="with" d={trace(left, circle([-0.5, 0], 0.5))} />
          <circle className="crumb" cx={left.x(c)} cy={left.y(c)} r={4} />
        </Sheet>
        <Sheet says="The stack of equal coins between two walls">
          {coins.map((k, j) => <path key={j} className={j === marked ? "coin coin--last" : "coin"} d={trace(right, k)} />)}
          {WALLS.map((k, j) => <path key={j} className="with" d={trace(right, k)} />)}
        </Sheet>
      </div>
      <div className="duo__say" aria-live="polite">
        <p>In the stack all coins are equal. The marked one is {h < 0.05 ? "in the middle" : `${dec(h, 1)} of its diameters ${t > 0 ? "above" : "below"} the middle`}.</p>
        <p>In the chain its image has the radius 1 / ({dec(Math.abs(t), 1)}² + 2) ≈ {dec(1 / (t * t + 2), 3)}, and its centre is about {dec(Math.abs(centre(chain[marked])[1]), 3)} {t < 0 ? "below" : "above"} the middle line. This is {dec(Math.abs(centre(chain[marked])[1]) * (t * t + 2) / 2, 1)} of its own diameters.</p>
        <p>The chain can stand in any place. It never has an end at the point on the left.</p>
      </div>
    </>
  );
}
