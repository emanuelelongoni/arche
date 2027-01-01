"use client";

import { useRef, useState } from "react";
import { Scrub } from "../kit";
import { dec } from "../numbers";
import { q } from "../lin-shared/exact";
import { Combination, Triple, whole } from "../lin-shared/parts";
import { Arrow, Name, Sheet, Tip, type P2, to } from "../lin-shared/sheet";
import { after, parts } from "./plane";
import "./invariant.css";

const S = 42;
const pair = (v: P2) => (
  <span className="triple">
    ({whole(v[0])}, {whole(v[1])})
  </span>
);

/** A vector of the reader's own under the map with the factors 5 and 2, and the direction in which it points after n times. */
export default function OwnWalk() {
  const svg = useRef<SVGSVGElement>(null);
  const [v, set] = useState<P2>([1, -1]);
  const [n, times] = useState(3);
  const w = after(v, n);
  const l = Math.hypot(...w);
  const tip: P2 = l ? [(w[0] / l) * 4.4, (w[1] / l) * 4.4] : [0, 0];
  const [a, b] = parts(v);
  const angle = (Math.atan2(Math.abs(w[0] - w[1]), Math.abs(w[0] + w[1])) * 180) / Math.PI;
  return (
    <div className="duo">
      <Sheet svg={svg} s={S} label="The vector, and its direction after some times">
        <svg x={0} y={0} width={480} height={420} viewBox="0 0 480 420" overflow="hidden">
          <path d={`M${to([-9, -9], S)}L${to([9, 9], S)}`} className="kept-line" />
          <path d={`M${to([-9, 18], S)}L${to([9, -18], S)}`} className="kept-line" />
          <Arrow v={tip} s={S} kind="b" thin />
        </svg>
        <Arrow v={v} s={S} kind="a" />
        <Name v={v} s={S}>
          v
        </Name>
        <Tip svg={svg} v={v} s={S} kind="a" name="Your vector v" most={3} on={set} />
      </Sheet>
      <div>
        <p>
          Pull at <i>v</i>, and apply <i>T</i> <Scrub value={n} min={0} max={10} px={22} label="How many times" on={times} /> {n === 1 ? "time" : "times"}. The thin arrow shows the direction of the result, not its length.
        </p>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p>
            <i>v</i> = <Triple v={v} /> = <Combination of={[{ c: q(a, 3), v: "(1, 1)" }, { c: q(b, 3), v: "(1, −2)" }]} />
          </p>
          <p>
            <i>T</i>
            {n !== 1 && <sup>{n}</sup>}
            <i>v</i> = {pair(w)}
          </p>
          {!l ? (
            <p>The vector 0 has no direction, and it stays 0.</p>
          ) : !b ? (
            <p>It lies on the line of (1, 1) and stays there. Each time it becomes 5 times as long.</p>
          ) : !a ? (
            <p>It lies on the line of (1, −2) and stays there. Each time it becomes twice as long. It never turns towards the other line.</p>
          ) : (
            <p>
              Its direction is {angle < 0.01 ? "less than 0.01" : dec(angle, 2)}° away from the line of (1, 1){a < 0 && ", on the side of (−1, −1)"}. {n < 10 ? "One more time?" : "The factor 5 has won."}
            </p>
          )}
        </div>
      </div>
    </div>
  );
}
