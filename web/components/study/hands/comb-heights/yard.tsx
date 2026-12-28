"use client";

import { useRef, useState } from "react";
import { Grip, Scrub, signed } from "../kit";
import { upTo } from "../grp-permutations/perm";
import { COLS, HOLE, ROWS, type Corner, inside, steps, towards } from "./walk";
import "./heights.css";

const S = 66;
const at = ([a, b]: Corner) => [36 + S * a, 30 + S * (ROWS - b)];
const START: Corner[] = [[1, 0], [2, 0], [3, 0], [3, 1], [3, 2], [2, 2], [1, 2], [1, 1]];
const often = (n: number) => (n === 0 ? "never" : n === 1 ? "once" : n === 2 ? "twice" : `${n} times`);

/** A walk through the yard with one stone missing: only the line counts. */
export default function Yard() {
  const [s, climb] = useState(3);
  const [way, go] = useState(START);
  const svg = useRef<SVGSVGElement>(null);
  const c = steps(way);
  const [up, down] = [c.filter((x) => x > 0).length, c.filter((x) => x < 0).length];
  const [first, here] = [way[0], way.at(-1)!];
  const home = first.join() === here.join();
  const w = up - down;
  const [x, y] = at(here);
  const hole = at([HOLE[0], HOLE[1] + 1]);
  const move = (to: Corner) => inside(to) && to.join() !== here.join() && go(towards(way, to));
  return (
    <>
      <p>
        Whoever crosses the line upwards climbs <Scrub value={s} min={-9} max={9} px={16} label="How much one climbs at the line" on={climb} />. Drag the point along the edges, or move it with the arrow keys.
      </p>
      <div className="duo">
        <svg ref={svg} viewBox={`0 0 ${72 + S * COLS} ${60 + S * ROWS}`} className="art art--square yard" role="group" aria-label={`A yard of ${COLS} times ${ROWS} stones, one of them missing`}>
          {upTo(COLS * ROWS).map((i) => {
            const [a, b] = [i % COLS, Math.floor(i / COLS)];
            const [px, py] = at([a, b + 1]);
            return <rect key={i} x={px} y={py} width={S} height={S} className={a === HOLE[0] && b === HOLE[1] ? "yard__hole" : "yard__stone"} />;
          })}
          <path className="yard__line" d={`M${hole[0] + S / 2} ${hole[1] + S / 2}H${72 + S * COLS - 8}`} />
          <path className="yard__way" d={`M${way.map((p) => at(p).join(" ")).join("L")}`} />
          <circle cx={at(first)[0]} cy={at(first)[1]} r={9} className="yard__home" />
          <Grip svg={svg} x={x} y={y} now={w * s} says={`Column ${here[0]}, row ${here[1]}, climbed ${w * s}`} kind="a" label="The walker" move={(px, py) => move([Math.round((px - 36) / S), ROWS - Math.round((py - 30) / S)])} nudge={(d, upright) => move(upright ? [here[0], here[1] + d] : [here[0] + d, here[1]])} />
        </svg>
        <div className="duo__say" aria-live="polite" style={{ "--say": "13em" } as React.CSSProperties}>
          <p className="big">{home ? (way.length === 1 ? "At home." : w * s ? `Home again, and ${Math.abs(w * s)} ${w * s > 0 ? "higher" : "lower"}.` : "Home again, at the same height.") : `On the way, ${w * s ? `${Math.abs(w * s)} ${w * s > 0 ? "higher" : "lower"} than at home` : "as high as at home"}.`}</p>
          <p>
            You have crossed the line {often(up)} upwards and {often(down)} downwards.
            {home && way.length > 1 && ` So w = ${signed(w)}, and the sum is ${signed(w)} · ${s < 0 ? `(${signed(s)})` : s} = ${signed(w * s)}.`}
          </p>
          <p>{home && way.length > 1 ? (w ? `You have gone around the hole ${w > 0 ? "" : "clockwise "}${often(Math.abs(w))}.` : "All in all you have not gone around the hole.") : "Go back to the ring, where you began."}</p>
          <p className="hands__acts">
            <button type="button" className="btn" onClick={() => go([here])}>Begin a new walk here</button>
          </p>
        </div>
      </div>
    </>
  );
}
