"use client";

import { useMemo, useRef, useState } from "react";
import { Choose, Grip } from "../kit";
import { clamp } from "../numbers";
import { GAUSS, say, type Num } from "../ring-quadratic/ring";
import { isStone, shore } from "./stones";
import "../ring-quadratic/grid.css";

/** Where the window begins, up and to the right of 0. */
const PLACES = [0, 100, 1000, 10000];
const [X, Y, D] = [40, 28, 14];
const [W, H] = [X * D + 28, Y * D + 28];

/** The reader moves the middle of a disc that grows until it meets a stone. */
export default function Lake() {
  const [place, choose] = useState(0);
  const [w, put] = useState<Num>([15, 10]);
  const [best, keep] = useState<Num>([15, 10]);
  const from = PLACES[place];
  const at = ([x, y]: Num) => [14 + (x - from) * D, H - 14 - (y - from) * D];
  const all = useMemo(() => {
    const out: Num[] = [];
    for (let y = from; y <= from + Y; y++) for (let x = from; x <= from + X; x++) if (isStone(x, y)) out.push([x, y]);
    return out;
  }, [from]);
  const svg = useRef<SVGSVGElement>(null);
  const { d2, at: stones } = shore(w);
  const top = shore(best).d2;
  const move = (x: number, y: number, start = from) => {
    const z: Num = [clamp(x, start, start + X), clamp(y, start, start + Y)];
    put(z);
    if (shore(z).d2 > top) keep(z);
  };
  const [cx, cy] = at(w);
  const first = stones.map((z) => say(GAUSS, z)).slice(0, 3);
  return (
    <>
      <p>Pull the middle of the disc. It grows until it meets the first stone. How large a lake can you find?</p>
      <Choose
        names={["near 0", ...PLACES.slice(1).map((n) => `beyond ${say(GAUSS, [n, n])}`)]}
        at={place}
        on={(i) => {
          choose(i);
          move(PLACES[i] + 15, PLACES[i] + 10, PLACES[i]);
        }}
        label="Where to look"
      />
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${W} ${H}`} className="art art--square" role="group" aria-label={`Around ${say(GAUSS, w)} there is no stone nearer than the square root of ${d2}`}>
          <clipPath id="rq-lake">
            <rect width={W} height={H} rx={14} />
          </clipPath>
          <rect width={W} height={H} rx={14} className="rq-field" />
          <g clipPath="url(#rq-lake)">
            <circle cx={cx} cy={cy} r={(Math.sqrt(d2) * D).toFixed(1)} className="rq-disc" />
            {all.map((z) => (
              <circle key={z.join()} cx={at(z)[0]} cy={at(z)[1]} r={3.6} className="rq-stone" />
            ))}
            {stones.map((z) => (
              <circle key={z.join()} cx={at(z)[0]} cy={at(z)[1]} r={7} className="rq-far" />
            ))}
          </g>
          <Grip svg={svg} x={cx} y={cy} now={w[0]} says={say(GAUSS, w)} kind="a" label="The middle of the disc" move={(x, y) => move(from + Math.round((x - 14) / D), from + Math.round((H - 14 - y) / D))} nudge={(d, up) => move(w[0] + (up ? 0 : d), w[1] + (up ? d : 0))} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "11em" } as React.CSSProperties}>
          <p className="big">{d2 ? `Around ${say(GAUSS, w)} the water reaches to √${d2}.` : `${say(GAUSS, w)} is a stone.`}</p>
          <p>
            {d2 > 0 && `The first ${stones.length === 1 ? "stone is" : "stones are"} ${first.join(", ")}${stones.length > 3 ? " and others" : ""}. `}
            Your largest lake so far has the radius √{top}, about {Math.sqrt(top).toFixed(1)}, around {say(GAUSS, best)}.
          </p>
          <p>{top < 13 ? "The theorem promises lakes of every radius. Look farther out." : "The theorem promises lakes of every radius, but not where they lie."}</p>
        </div>
      </div>
    </>
  );
}
